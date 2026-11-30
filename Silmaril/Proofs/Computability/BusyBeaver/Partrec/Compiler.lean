module

public import Silmaril.Computability.BusyBeaver.Partrec.List.Defs
import Silmaril.Computability.BusyBeaver.Uniform.TM0.Thms
import Silmaril.Proofs.Computability.BusyBeaver.Composition.FiniteSupport

public section

namespace Silmaril.Computability.BusyBeaver.PartrecCompiler.Proofs

open Turing Turing.PartrecToTM2
open Composition.Compiler (Control)
open Composition.Compiler.Proofs

private theorem mem_downward (q l : Λ') : l ∈ downward q ↔ l ∈ trStmts₁ q := by
  induction q with
  | read f ih => simp [downward, trStmts₁, List.mem_flatMap, locals_complete, ih]
  | pred a b iha ihb =>
    simp [downward, trStmts₁, iha, ihb]
    tauto
  | _ => simp_all [downward, trStmts₁]

private theorem mem_sourceLabels (c : ToPartrec.Code) (k : Cont') (l : Λ') :
    l ∈ sourceLabels c k ↔ l ∈ codeSupp' c k := by
  induction c generalizing k <;> simp_all [sourceLabels, codeSupp', mem_downward]
  tauto

private theorem mem_tapeLabels (c : ToPartrec.Code) (l : Label) :
    l ∈ tapeLabels c ↔ l ∈ TM2to1.trSupp tr (codeSupp c .halt) := by
  classical
  have hl (a : Λ') : l ∈ Composition.Compiler.stackLabels (tr a) ↔
      l ∈ TM2to1.trStmts₁ (tr a) := mem_stackLabels (tr a) l
  simp [tapeLabels, TM2to1.trSupp, List.mem_flatMap, mem_sourceLabels, hl,
    codeSupp, contSupp_halt]

private theorem mem_postLabels (c : ToPartrec.Code) (p : TM1to0.Λ' tm1) :
    p ∈ postLabels (tapeProgram c) ↔ p ∈ TM1to0.trStmts tm1 (TM2to1.trSupp tr (codeSupp c .halt)) := by
  classical
  change Option (TM1.Stmt _ _ _) × Option Γ' at p
  rcases p with ⟨s, v⟩
  let support := TM2to1.trSupp tr (codeSupp c .halt)
  unfold postLabels tapeProgram
  rw [List.flatMap_map]
  change (s, v) ∈ Composition.Compiler.pairs
      (none :: ((tapeLabels c).flatMap fun l => Composition.Compiler.subterms (tm1 l)).map some)
      locals ↔ (s, v) ∈ TM1.stmts tm1 support ×ˢ Finset.univ
  rw [mem_pairs, Finset.mem_product]
  simp only [locals_complete, Finset.mem_univ, and_true]
  cases s with
  | none => simp [TM1.stmts]
  | some s =>
    simp only [List.mem_cons, reduceCtorEq, false_or, List.mem_map, List.mem_flatMap,
      Option.some.injEq, TM1.stmts, Finset.mem_insertNone, Finset.mem_biUnion]
    simp only [exists_eq_right, mem_subterms, mem_tapeLabels, Option.mem_def, Option.some.injEq,
      forall_eq', support]

private theorem postLabels_support (c : ToPartrec.Code) :
    let _ := entry c
    TM0.Supports (tm0 (entry c)) {l | l ∈ postLabels (tapeProgram c)} := by
  let _ := entry c
  have h := TM1to0.tr_supports tm1 (TM2to1.tr_supports tr (tr_supports c .halt))
  exact ⟨(mem_postLabels c _).mpr h.1,
    fun ht hs => (mem_postLabels c _).mpr (h.2 ht ((mem_postLabels c _).mp hs))⟩

private theorem cached_eq (c : ToPartrec.Code) : cached (tapeProgram c) = tm1 := by
  funext l
  unfold tapeProgram
  generalize tapeLabels c = labels
  induction labels with
  | nil => rfl
  | cons x xs ih =>
    let _ : DecidableEq Label := Composition.Compiler.labelEq
    change (match ((x, tm1 x) :: xs.map (fun y => (y, tm1 y))).lookup l with
      | some s => s
      | none => tm1 l) = tm1 l
    rw [List.lookup_cons]
    by_cases h : l = x
    · subst x
      rw [beq_self_eq_true]
    · have hl : (l == x) = false := Bool.eq_false_iff.mpr (fun h' => h (beq_iff_eq.mp h'))
      rw [hl]
      exact ih

private theorem cacheStore_apply {X : Type} (f : Option Γ' → X) (v : Option Γ') : (cacheStore f).get v = f v := by
  cases v with
  | none => rfl
  | some v => cases v <;> rfl

private theorem cacheSymbols_eq (f : TapeSymbol → Nat) : (cacheSymbols f).get = f := by
  funext a
  rcases a with ⟨mark, track⟩
  have ht : tracks (track .main) (track .rev) (track .aux) (track .stack) = track := by
    funext k
    cases k <;> rfl
  cases mark <;> simp [cacheSymbols, Lookup.withData, cacheStore_apply, ht]

private theorem gotoIndices_eq (program : List (Label × Statement)) (index : Control PostLabel → Nat)
    (l : Label) (v : Option Γ') :
    (gotoIndices program index).get (l, v) = index (.back (some (cached program l), v)) := by
  induction program with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨k, s⟩ := entry
    let _ : DecidableEq Label := Composition.Compiler.labelEq
    simp only [gotoIndices, Lookup.withData, cached, List.map_cons, List.lookup_cons]
    cases l == k
    · exact ih
    · simp [cacheStore_apply]

private theorem indexedAux_eq (program : List (Label × Statement)) (index : Control PostLabel → Nat)
    (s : Statement) (a : TapeSymbol) (v : Option Γ') :
    (indexedAux index (gotoIndices program index) s).get (a, v) =
      let (q, action) := TM1to0.trAux (cached program) a s v
      (index (match action with | .move _ => .read q | .write _ => .back q), action) := by
  induction s generalizing v with
  | branch p s t is it => cases h : p a v <;> simp [indexedAux, Lookup.withData, TM1to0.trAux, h, is, it]
  | _ => simp_all [indexedAux, Lookup.withData, TM1to0.trAux, cacheStore_apply, gotoIndices_eq]

set_option backward.isDefEq.respectTransparency false in
private theorem indexedRow_eq (initial : Inhabited PostLabel) (program : List (Label × Statement))
    (index : Control PostLabel → Nat) (symbol : TapeSymbol → Nat) (q : Control PostLabel) (a : TapeSymbol) :
    letI := initial
    let m : TM0.Machine TapeSymbol PostLabel := TM1to0.tr (cached program)
    (indexedRow default index symbol (gotoIndices program index) q).get a =
      ((Composition.Compiler.blankMachine m (default : TapeSymbol)).transition q a).map
        (fun i => (symbol i.write, match i.move with | .left => false | .right => true, index i.target)) := by
  dsimp only
  cases q with
  | start => rfl
  | back => rfl
  | read p =>
    obtain ⟨s, v⟩ := p
    cases s with
    | none => rfl
    | some s =>
      rw [indexedRow]
      dsimp only [Lookup.withData]
      rw [indexedAux_eq]
      generalize h : TM1to0.trAux (cached program) a s v = next
      obtain ⟨q, action⟩ := next
      cases action with
      | move d =>
        cases d <;> simp [Composition.Compiler.blankMachine, TM1to0.tr, h]
      | write => simp [Composition.Compiler.blankMachine, TM1to0.tr, h]

private theorem indexedBody_eq (initial : Inhabited PostLabel) (program : List (Label × Statement)) :
    letI := initial
    let m : TM0.Machine TapeSymbol PostLabel := TM1to0.tr (cached program)
    indexedBody initial program = TableCode.TM0Body.ofLists m (postLabels program) alphabet := by
  dsimp only
  simp only [indexedBody, cacheSymbols_eq, TableCode.TM0Body.ofLists, TableCode.encode,
    Composition.Compiler.indexed, Composition.Compiler.indexedMachine, Option.map_map, Function.comp_def,
    materializeRow, Composition.Compiler.decode, List.getElem_toArray, indexedRow_eq initial]
  rfl

theorem compileList_halts (c : ToPartrec.Code) (xs : List Nat) :
    (compileList c xs).Halts ↔ (c.eval xs).Dom := by
  let _ := entry c
  unfold compileList
  dsimp only
  rw [indexedBody_eq, cached_eq c]
  change ((TableCode.TM0Body.ofLists (tm0 (entry c)) (postLabels (tapeProgram c))
    alphabet).withInput (TM2to1.trInit K'.main (trList xs))).Halts ↔ _
  rw [TableCode.TM0Body.withInput_halts _ _ _ (postLabels_support c)
    (fun a => List.mem_cons_of_mem _ (alphabet_complete a)), tm0, TM1to0.tr_eval]
  let input := trList xs
  have h := TM2to1.tr_eval_dom tr K'.main input
  refine h.trans ?_
  have hinit : TM2.init K'.main input = PartrecToTM2.init c xs := by
    change TM2.Cfg.mk (some (trNormal c Cont'.halt)) none
      (Function.update (fun _ => []) K'.main input) =
      TM2.Cfg.mk (some (trNormal c Cont'.halt)) none (K'.elim input [] [] [])
    congr 1
    funext k
    cases k <;> rfl
  change (StateTransition.eval (TM2.step tr) (TM2.init K'.main input)).Dom ↔ _
  rw [hinit, PartrecToTM2.tr_eval]
  rfl

end Silmaril.Computability.BusyBeaver.PartrecCompiler.Proofs
