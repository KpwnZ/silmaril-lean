module

public import Silmaril.Computability.BusyBeaver.Uniform.TM0.Defs
import Silmaril.Proofs.Computability.BusyBeaver.Uniform.Evaluation
import Silmaril.Proofs.Computability.BusyBeaver.Uniform.Bootstrap
import Silmaril.Proofs.Computability.BusyBeaver.Composition.BlankMachine
import Silmaril.Proofs.Computability.BusyBeaver.Composition.FiniteSupport
import Silmaril.Proofs.Computability.BusyBeaver.Composition.Indexing
import Silmaril.Proofs.Computability.BusyBeaver.Composition.Simulation

public section

namespace Silmaril.Computability.BusyBeaver.TableCode.Proofs

open Turing
open Composition.Compiler hiding encode decode

private theorem mk₁_trailing_blank {A : Type} [Inhabited A] (xs : List A) :
    Tape.mk₁ (xs ++ [default]) = Tape.mk₁ xs := by
  have h : ListBlank.mk (xs ++ [default]) = ListBlank.mk xs :=
    Quotient.sound' (Or.inr ⟨1, rfl⟩)
  exact congrArg (Tape.mk' (ListBlank.mk [])) h

private theorem view_init (p : TableCode) (q : Nat) (xs : List Nat) :
    p.view (init q xs) =
      (Fin.ofNat (p.1 + 1) q, Tape.mk₁ (xs.map (Fin.ofNat (p.2.1 + 1)))) := by
  cases xs <;> rfl

private theorem idx_of_val {n : Nat} (i : Fin (n + 1)) : Fin.ofNat (n + 1) i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem tm0Body_spec {A L : Type} [Inhabited A] [Inhabited L] [DecidableEq A] [DecidableEq L]
    (m : TM0.Machine A L) (ls : List L) (symbols : List A)
    (hls : TM0.Supports m {l | l ∈ ls}) (hsym : ∀ a, a ∈ default :: symbols) :
    let body := TM0Body.ofLists m ls symbols
    body.start < body.table.1 + 1 ∧ (∀ a, body.symbol a < body.table.2.1 + 1) ∧
    ∀ xs : List A, (∃ n, body.table.runFrom (init body.start (xs.map body.symbol ++ [0])) n = none) ↔
      (TM0.eval m xs).Dom := by
  let states := controls ls
  let raw := blankMachine m (default : A)
  let program := indexed raw states symbols
  let b := TableCode.encode program
  let entry := Composition.Compiler.encode states (.read default)
  let symbol := Composition.Compiler.encode symbols
  have closed := Composition.Compiler.Proofs.controls_closed m ls hls (default : A)
  have entryMem : .read default ∈ default :: states :=
    List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, by exact hls.1, by simp⟩)
  have entryExact : Composition.Compiler.decode states entry = .read default :=
    Composition.Compiler.Proofs.decode_encode _ _ entryMem
  have symbolExact (a : A) : Composition.Compiler.decode symbols (symbol a) = a :=
    Composition.Compiler.Proofs.decode_encode _ _ (hsym a)
  refine ⟨entry.isLt, fun a => (symbol a).isLt, ?_⟩
  intro xs
  let c : Config (Fin (states.length + 1)) (Fin (symbols.length + 1)) :=
    ⟨entry, 0, Tape.mk₁ (xs.map symbol)⟩
  have tapeExact :
      (c.tape.map ⟨Composition.Compiler.decode symbols, rfl⟩) = (Tape.mk₁ xs : Tape A) := by
    change (Tape.mk₁ (xs.map symbol)).map ⟨Composition.Compiler.decode symbols, rfl⟩ = _
    rw [Tape.map_mk₁]
    congr 1
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [symbolExact, ih]
  have hcfg : decodeConfig states symbols c = boundary (TM0.init xs) 0 := by
    change Config.mk (Composition.Compiler.decode states entry) 0 (c.tape.map ⟨Composition.Compiler.decode symbols, rfl⟩) =
      Config.mk (.read (default : L)) 0 (Tape.mk₁ xs)
    rw [entryExact, tapeExact]
  have encodedWord :
      ((xs.map (fun a => (symbol a).val)) ++ [0]).map (Fin.ofNat (symbols.length + 1)) =
        xs.map symbol ++ [default] := by
    have he : (fun a : A => Fin.ofNat (symbols.length + 1) (symbol a).val) = symbol :=
      funext fun a => idx_of_val (symbol a)
    rw [List.map_append, List.map_map]
    change List.map (fun a => Fin.ofNat (symbols.length + 1) (symbol a).val) xs ++
      [Fin.ofNat (symbols.length + 1) 0] = _
    rw [he]
    rfl
  have hview :
      b.view (init entry.val (xs.map (fun a => (symbol a).val) ++ [0])) = (c.state, c.tape) :=
    (view_init b _ _).trans (Prod.ext (idx_of_val entry)
      ((congrArg Tape.mk₁ encodedWord).trans (mk₁_trailing_blank _)))
  have hr (n : Nat) :
      b.runFrom (init entry.val (xs.map (fun a => (symbol a).val) ++ [0])) n = none ↔
        raw.runFrom n (boundary (TM0.init xs) 0) = none := by
    have h1 := runFrom_none b _ c hview n
    have h2 := Composition.Compiler.Proofs.indexed_runFrom raw states symbols closed hsym n c
    rw [hcfg] at h2
    have hm : b.machine = indexedMachine raw states symbols := encode_machine program
    rw [hm] at h1
    refine h1.trans ?_
    rw [← h2]
    exact Option.map_eq_none_iff.symm
  refine (exists_congr hr).trans ?_
  rw [← Composition.Proofs.haltTimeFrom_dom_iff_runFrom_none]
  exact Composition.Compiler.Proofs.boundary_dom m default xs

theorem tm0Body_withInput_halts {A L : Type} [Inhabited A] [Inhabited L]
    [DecidableEq A] [DecidableEq L] (m : TM0.Machine A L) (ls : List L) (symbols : List A)
    (hls : TM0.Supports m {l | l ∈ ls}) (hsym : ∀ a, a ∈ default :: symbols) (xs : List A) :
    ((TM0Body.ofLists m ls symbols).withInput xs).Halts ↔ (TM0.eval m xs).Dom := by
  have spec := tm0Body_spec m ls symbols hls hsym
  let b := TM0Body.ofLists m ls symbols
  change b.start < b.table.1 + 1 ∧ (∀ a, b.symbol a < b.table.2.1 + 1) ∧ _ at spec
  let input := if xs.isEmpty then [default] else xs
  have hword : input.map b.symbol ≠ [] := by cases xs <;> simp [input]
  have hvalid : ∀ a ∈ input.map b.symbol, a < b.table.2.1 + 1 := by
    rintro _ ha
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp ha
    exact spec.2.1 a
  change (b.table.load b.start (input.map b.symbol)).Halts ↔ _
  refine (halts_iff_blocked _).trans
    ((load_halt_iff b.table b.start _ hword spec.1 hvalid).trans ((spec.2.2 input).trans ?_))
  have ht : Tape.mk₁ input = Tape.mk₁ xs := by
    cases xs with
    | nil => exact mk₁_trailing_blank []
    | cons _ _ => rfl
  change (StateTransition.eval (TM0.step m) ⟨default, Tape.mk₁ input⟩).Dom ↔
    (StateTransition.eval (TM0.step m) ⟨default, Tape.mk₁ xs⟩).Dom
  rw [ht]

/-- Existential form of extraction, used when a proof supplies only a `Finset`. -/
theorem tm0_body {A L : Type} [Inhabited A] [Inhabited L] [Fintype A]
    (m : TM0.Machine A L) (S : Finset L) (hs : TM0.Supports m ↑S) :
    ∃ (b : TableCode) (q : Nat) (symbol : A → Nat), q < b.1 + 1 ∧
      (∀ a, symbol a < b.2.1 + 1) ∧
      ∀ xs : List A,
        (∃ n, b.runFrom (init q (xs.map symbol ++ [0])) n = none) ↔ (TM0.eval m xs).Dom := by
  classical
  let ls := S.toList
  let symbols := (Finset.univ : Finset A).toList
  have hls : TM0.Supports m {l | l ∈ ls} :=
    ⟨Finset.mem_toList.mpr hs.1, fun h hl =>
      Finset.mem_toList.mpr (hs.2 h (Finset.mem_toList.mp hl))⟩
  have hsym (a : A) : a ∈ default :: symbols :=
    List.mem_cons_of_mem _ (Finset.mem_toList.mpr (Finset.mem_univ a))
  let body := TM0Body.ofLists m ls symbols
  exact ⟨body.table, body.start, body.symbol, tm0Body_spec m ls symbols hls hsym⟩

end Silmaril.Computability.BusyBeaver.TableCode.Proofs
