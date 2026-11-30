module

public import Silmaril.Computability.BusyBeaver.Uniform.TM0.Defs
public import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Fintype.OfMap

@[expose] public section

namespace Silmaril.Computability.BusyBeaver.PartrecCompiler

open Turing Turing.PartrecToTM2
open Composition.Compiler

/-- Possible values of the Partrec stack interpreter's finite store. -/
def locals : List (Option Γ') := [none, some .consₗ, some .cons, some .bit0, some .bit1]

/-- The downward label closure used by the Partrec interpreter, in list form. -/
def downward : Λ' → List Λ'
  | q@(.move _ _ _ k) => q :: downward k
  | q@(.clear _ _ k) => q :: downward k
  | q@(.copy k) => q :: downward k
  | q@(.push _ _ k) => q :: downward k
  | q@(.read f) => q :: locals.flatMap (fun a => downward (f a))
  | q@(.succ k) => q :: unrev k :: downward k
  | q@(.pred k l) => q :: (downward k ++ unrev l :: downward l)
  | q@(.ret _) => [q]

/-- The labels visited while evaluating the code, up to its supplied continuation.
This list follows the pinned compiler's `codeSupp'` equations. -/
def sourceLabels : ToPartrec.Code → Cont' → List Λ'
  | c@.zero', k => downward (trNormal c k)
  | c@.succ, k => downward (trNormal c k)
  | c@.tail, k => downward (trNormal c k)
  | c@(.cons f fs), k =>
    downward (trNormal c k) ++
      (sourceLabels f (.cons₁ fs k) ++
        (downward
            (move₂ (fun _ => false) .main .aux <|
              move₂ (fun s => s = Γ'.consₗ) .stack .main <|
                move₂ (fun _ => false) .aux .stack <| trNormal fs (.cons₂ k)) ++
          (sourceLabels fs (.cons₂ k) ++ downward (head .stack <| .ret k))))
  | c@(.comp f g), k =>
    downward (trNormal c k) ++
      (sourceLabels g (.comp f k) ++ sourceLabels f k)
  | c@(.case f g), k => downward (trNormal c k) ++ (sourceLabels f k ++ sourceLabels g k)
  | c@(.fix f), k =>
    downward (trNormal c k) ++
      (sourceLabels f (.fix f k) ++ (downward (.clear natEnd .main (trNormal f (.fix f k))) ++ [.ret k]))

abbrev TapeSymbol := TM2to1.Γ' K' (fun _ => Γ')
abbrev Label := TM2to1.Λ' K' (fun _ => Γ') Λ' (Option Γ')

/-- The four tape tracks used by Mathlib's TM2-to-TM1 translation. -/
def tracks (m r a s : Option Γ') : K' → Option Γ'
  | .main => m
  | .rev => r
  | .aux => a
  | .stack => s

/-- In the compiler alphabet, each track is either a stack symbol or an empty cell.
The Boolean marks the bottom of the stacks. -/
def alphabet : List TapeSymbol :=
  (pairs [false, true] (pairs (pairs locals locals) (pairs locals locals))).map
    fun (mark, (m, r), (a, s)) => (mark, tracks m r a s)

instance stackFintype : Fintype K' :=
  Fintype.ofList [.main, .rev, .aux, .stack] (fun k => by cases k <;> simp)

instance symbolEq : DecidableEq TapeSymbol := fun (b, f) (c, g) =>
  decidable_of_iff (b = c ∧ f .main = g .main ∧ f .rev = g .rev ∧
    f .aux = g .aux ∧ f .stack = g .stack) (by
    constructor
    · rintro ⟨rfl, hm, hr, ha, hs⟩
      refine congrArg (fun h => (b, h)) (funext fun k => ?_)
      cases k <;> assumption
    · intro h
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩)

/-- The TM1 control list includes normal labels and the compiler's stack traversals. -/
def tapeLabels (c : ToPartrec.Code) : List Label :=
  (sourceLabels c .halt).eraseDups.flatMap fun l => .normal l :: stackLabels (tr l)

/-- Mathlib's compiled TM1 program. -/
def tm1 : Label → TM1.Stmt TapeSymbol Label (Option Γ') := TM2to1.tr tr

/-- Use the Mathlib entry label for the supplied list program. -/
@[implicit_reducible] def entry (c : ToPartrec.Code) : Inhabited Λ' := ⟨trNormal c .halt⟩

/-- Mathlib's compiled TM0 program, using the supplied entry instance. -/
def tm0 (initial : Inhabited Λ') :=
  letI := initial
  TM1to0.tr tm1

abbrev Statement := TM1.Stmt TapeSymbol Label (Option Γ')

/-- Materialize the supported TM1 entry statements once. -/
def tapeProgram (c : ToPartrec.Code) : List (Label × Statement) :=
  (tapeLabels c).map fun l => (l, tm1 l)

/-- Reuse a materialized entry statement when the label occurs in the program. -/
def cached (program : List (Label × Statement)) (l : Label) : Statement :=
  letI : DecidableEq Label := labelEq
  match program.lookup l with
  | some s => s
  | none => tm1 l

/-- Enumerate the statement closures and their finite stores. -/
def postLabels (program : List (Label × Statement)) : List (TM1to0.Λ' tm1) :=
  pairs (none :: (program.flatMap fun (_, s) => subterms s).map some) locals

theorem locals_complete (v : Option Γ') : v ∈ locals := by
  rcases v with _ | v
  · simp [locals]
  cases v <;> simp [locals]

theorem alphabet_complete (x : TapeSymbol) : x ∈ alphabet := by
  rcases x with ⟨bit, track⟩
  refine List.mem_map.mpr
    ⟨(bit, (track .main, track .rev), (track .aux, track .stack)), ?_, ?_⟩
  · simp [pairs, List.mem_flatMap, locals_complete, show bit = false ∨ bit = true by cases bit <;> simp]
  · apply congrArg (fun f => (bit, f))
    funext k
    cases k <;> rfl

/-- Compare a statement's function field on the explicit finite domain. -/
@[specialize] def fieldEq {X : Type} [DecidableEq X]
    (f g : TapeSymbol → Option Γ' → X) : Decidable (f = g) :=
  decidable_of_iff (alphabet.all fun a => locals.all fun v => decide (f a v = g a v)) (by
    simp only [List.all_eq_true, decide_eq_true_eq]
    exact ⟨fun h => funext fun a => funext fun v => h a (alphabet_complete a) v (locals_complete v),
      fun h => by subst g; intros; rfl⟩)

/-- Compare statements over the enumerated domain, sharing identical statement and function fields. -/
def stmtEq (p q : Statement) : Decidable (p = q) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) p q fun _ => by
    cases p <;> cases q <;> try (refine isFalse ?_; intro h; cases h; done)
    case move.move d s e t =>
      letI := stmtEq s t
      exact decidable_of_iff (d = e ∧ s = t) (by simp)
    case write.write f s g t =>
      letI := stmtEq s t
      letI := withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) f g (fun _ => fieldEq f g)
      exact decidable_of_iff (s = t ∧ f = g) (by simp [and_comm])
    case load.load f s g t =>
      letI := stmtEq s t
      letI := withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) f g (fun _ => fieldEq f g)
      exact decidable_of_iff (s = t ∧ f = g) (by simp [and_comm])
    case branch.branch f sl sr g tl tr =>
      letI := stmtEq sl tl
      letI := stmtEq sr tr
      letI := withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) f g (fun _ => fieldEq f g)
      exact decidable_of_iff (sl = tl ∧ sr = tr ∧ f = g) (by
        rw [TM1.Stmt.branch.injEq]
        exact ⟨fun ⟨l, r, h⟩ => ⟨h, l, r⟩, fun ⟨h, l, r⟩ => ⟨l, r, h⟩⟩)
    case goto.goto f g =>
      letI : DecidableEq Label := labelEq
      letI := withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) f g (fun _ => fieldEq f g)
      exact decidable_of_iff (f = g) (by simp)
    case halt.halt => exact isTrue rfl
termination_by structural p

instance postLabelEq : DecidableEq (TM1to0.Λ' tm1) := by
  letI : DecidableEq Statement := stmtEq
  change DecidableEq (Option (TM1.Stmt TapeSymbol Label (Option Γ')) × Option Γ')
  exact fun p q => decidable_of_iff (p.2 = q.2 ∧ p.1 = q.1) (by
    exact ⟨fun h => Prod.ext h.2 h.1, fun h => ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩⟩)

abbrev PostLabel := TM1to0.Λ' tm1

/-- Package a lookup so its setup runs before the returned function is applied. -/
structure Lookup (A B : Type) where
  get : A → B

/-- Keep the prepared data outside the lookup closure. -/
@[noinline] def Lookup.withData {A B X : Type} (data : X) (read : X → A → B) : Lookup A B :=
  ⟨read data⟩

/-- A row of materialized values for the five possible stores. -/
structure StoreTable (X : Type) where
  empty : X
  consList : X
  cons : X
  bit0 : X
  bit1 : X

def StoreTable.get {X : Type} (row : StoreTable X) : Option Γ' → X
  | none => row.empty
  | some .consₗ => row.consList
  | some .cons => row.cons
  | some .bit0 => row.bit0
  | some .bit1 => row.bit1

/-- Precompute one result for each of the compiler's five store values. -/
def cacheStore {X : Type} (f : Option Γ' → X) : StoreTable X :=
  ⟨f none, f (some .consₗ), f (some .cons), f (some .bit0), f (some .bit1)⟩

/-- Tabulate a numerical function of the marker and the four tape tracks. -/
def cacheSymbols (f : TapeSymbol → Nat) : Lookup TapeSymbol Nat :=
  let cache mark := cacheStore fun m => cacheStore fun r => cacheStore fun a => cacheStore fun s =>
    f (mark, tracks m r a s)
  Lookup.withData (cache false, cache true) fun (unmarked, marked) (mark, track) =>
    let cache := if mark then marked else unmarked
    let main := cache.get (track .main)
    let rev := main.get (track .rev)
    let aux := rev.get (track .aux)
    aux.get (track .stack)

/-- Cache the encoded destination of each TM1 `goto` for every store value. -/
def gotoIndices (program : List (Label × Statement)) (index : Control PostLabel → Nat) :
    Lookup (Label × Option Γ') Nat :=
  let targets := program.map fun (l, s) => (l, cacheStore (fun v => index (.back (some s, v))))
  Lookup.withData targets fun targets (l, v) =>
    letI : DecidableEq Label := labelEq
    match targets.lookup l with
    | some f => f.get v
    | none => index (.back (some (tm1 l), v))

/-- The same transitions as `TM1to0.trAux`, with destination indices cached across tape symbols. -/
def indexedAux (index : Control PostLabel → Nat) (go : Lookup (Label × Option Γ') Nat) :
    Statement → Lookup (TapeSymbol × Option Γ') (Nat × TM0.Stmt TapeSymbol)
  | .move d s =>
    let target := cacheStore fun v => index (.read (some s, v))
    Lookup.withData target fun target (_, v) => (target.get v, .move d)
  | .write f s =>
    let target := cacheStore fun v => index (.back (some s, v))
    Lookup.withData target fun target (a, v) => (target.get v, .write (f a v))
  | .load f s =>
    let next := indexedAux index go s
    Lookup.withData next fun next (a, v) => next.get (a, f a v)
  | .branch f s t =>
    let yes := indexedAux index go s
    let no := indexedAux index go t
    Lookup.withData (yes, no) fun (yes, no) (a, v) => (cond (f a v) yes no).get (a, v)
  | .goto f => ⟨fun (a, v) => (go.get (f a v, v), .write a)⟩
  | .halt =>
    let target := cacheStore fun v => index (.back (none, v))
    Lookup.withData target fun target (a, v) => (target.get v, .write a)

/-- Compute one numerical transition row, sharing destination indices across its columns. -/
def indexedRow (start : PostLabel) (index : Control PostLabel → Nat)
    (symbol : TapeSymbol → Nat) (go : Lookup (Label × Option Γ') Nat) :
    Control PostLabel → Lookup TapeSymbol (Option InstructionCode)
  | .start =>
    let target := index (.back start)
    let mark := symbol default
    Lookup.withData (mark, target) fun (mark, target) _ => some (mark, true, target)
  | .back q =>
    let target := index (.read q)
    Lookup.withData target fun target a => some (symbol a, false, target)
  | .read (none, _) => ⟨fun _ => none⟩
  | .read (some s, v) =>
    let step := indexedAux index go s
    Lookup.withData step fun step a =>
      match step.get (a, v) with
      | (q, .move .left) => some (symbol a, false, q)
      | (q, .move .right) => some (symbol a, true, q)
      | (q, .write b) => some (symbol b, true, q)

/-- Evaluate a prepared lookup on all columns. -/
@[noinline] def materializeRow {A B : Type} (row : Lookup A B) (symbols : Array A) : List B :=
  List.ofFn fun (a : Fin symbols.size) => row.get symbols[a.val]

/-- Extract the TM0 body, evaluating the row setup once per control state. -/
def indexedBody (initial : Inhabited PostLabel) (program : List (Label × Statement)) :
    TableCode.TM0Body TapeSymbol :=
  letI := initial
  let states := controls (postLabels program)
  let index q := (Composition.Compiler.encode states q).val
  let symbol := (cacheSymbols fun a => (Composition.Compiler.encode alphabet a).val).get
  let go := gotoIndices program index
  let controls := (default :: states).toArray
  let symbols := (default :: alphabet).toArray
  let table : TableCode := (states.length, alphabet.length, List.ofFn fun (q : Fin (states.length + 1)) =>
    let row := indexedRow default index symbol go (controls[q.val]'(by simp [controls]))
    materializeRow row symbols)
  ⟨table, index (.read default), symbol⟩

/-- Compile a supplied Mathlib list program and its input to an indexed blank-start table. -/
def compileList (c : ToPartrec.Code) (xs : List Nat) : TableCode :=
  letI := entry c
  let program := tapeProgram c
  let initial : Inhabited PostLabel := ⟨(some (cached program (.normal default)), none)⟩
  (indexedBody initial program).withInput
    (TM2to1.trInit K'.main (trList xs))

end Silmaril.Computability.BusyBeaver.PartrecCompiler
