module

public import Silmaril.Computability.UniformHaltingClock.Initialization.Thms
import Mathlib.Data.Fintype.Sum

@[expose] public section

namespace Silmaril.Computability.UniformHaltingClock.PolynomialTally

open Initialization

inductive Stack where
  | input | scratch | fuel
  deriving DecidableEq

/-- Scratch holds raw symbols (`inl`), temporary base tokens (`inr false`),
and current-power tokens (`inr true`). -/
abbrev Scratch (α : Type) := α ⊕ Bool
abbrev Memory (α : Type) := Option (Scratch α)

def Cell (α : Type) : Stack → Type
  | .input => α
  | .scratch => Scratch α
  | .fuel => Unit

inductive Statement (α Label : Type) where
  | push (stack : Stack) (symbol : Memory α → Cell α stack) (next : Statement α Label)
  | pop (stack : Stack) (read : Option (Cell α stack) → Memory α) (next : Statement α Label)
  | branch (test : Memory α → Bool) (yes no : Statement α Label)
  | goto (label : Option Label)

abbrev Contents (α : Type) := ∀ stack, List (Cell α stack)

def contentsOf {α : Type} (input : List α) (scratch : List (Scratch α)) (fuel : List Unit) : Contents α
  | .input => input
  | .scratch => scratch
  | .fuel => fuel

def write {α : Type} (contents : Contents α) : (k : Stack) → List (Cell α k) → Contents α
  | .input, v => contentsOf v (contents .scratch) (contents .fuel)
  | .scratch, v => contentsOf (contents .input) v (contents .fuel)
  | .fuel, v => contentsOf (contents .input) (contents .scratch) v

/-- Evaluate one preparation statement, up to its next label. -/
def Statement.eval {α Label : Type} : Statement α Label → Memory α → Contents α →
    Option Label × Memory α × Contents α
  | .push k symbol next, memory, contents =>
    next.eval memory (write contents k (symbol memory :: contents k))
  | .pop k read next, _, contents =>
    next.eval (read (contents k).head?) (write contents k (contents k).tail)
  | .branch test yes no, memory, contents =>
    bif test memory then yes.eval memory contents else no.eval memory contents
  | .goto label, memory, contents => (label, memory, contents)

inductive Phase where
  | save | base | multiply | copyBase | restoreBase | nextPower | scale | clearBase | restoreInput
  deriving DecidableEq

instance : Fintype Phase where
  elems := {.save, .base, .multiply, .copyBase, .restoreBase, .nextPower, .scale, .clearBase, .restoreInput}
  complete phase := by cases phase <;> simp

abbrev Label (degree : Nat) := Phase × Fin (degree + 1)

def first (degree : Nat) : Fin (degree + 1) := ⟨degree, Nat.lt_succ_self _⟩

def previous {degree : Nat} (remaining : Fin (degree + 1)) : Fin (degree + 1) :=
  ⟨remaining.val - 1, (Nat.sub_le ..).trans_lt remaining.isLt⟩

/-- Emit a fixed number of pushes inside one finite TM2 statement. -/
def pushTicks {α Label : Type} : Nat → Statement α Label → Statement α Label
  | 0, next => next
  | n + 1, next => .push .fuel (fun _ => ()) (pushTicks n next)

/-- Save the word before borrowing the input stack for the unary base. Each
power stage copies and restores the base once per current-power token. -/
def statement {α : Type} (token : α) (coefficient : Nat) {degree : Nat} :
    Label degree → Statement α (Label degree)
  | (phase, remaining) =>
    let go := fun p => Statement.goto (some (p, remaining))
    let popInput := Statement.pop .input (Option.map Sum.inl)
    let popScratch := Statement.pop .scratch id
    let popFuel := Statement.pop .fuel (Option.map fun _ => Sum.inr false)
    let pushToken := Statement.push .input (fun _ => token)
    let pushTemp := Statement.push .scratch (fun _ => Sum.inr false)
    let pushCounter := Statement.push .scratch (fun _ => Sum.inr true)
    let present := Option.isSome
    let isTemp := fun m : Memory α => match m with | some (.inr false) => true | _ => false
    let isCounter := fun m : Memory α => match m with | some (.inr true) => true | _ => false
    let putBack := fun next => Statement.branch present (.push .scratch (fun m => m.getD (.inr false)) next) next
    match phase with
    | .save => popInput (pushTicks 1 (.branch present
        (.push .scratch (fun m => m.getD (.inr false)) (go .save)) (go .base)))
    | .base => popFuel (.branch present (pushToken (go .base)) (pushCounter (go .multiply)))
    | .multiply =>
      if remaining.val = 0 then go .scale
      else popScratch (.branch isCounter (go .copyBase) (putBack (go .nextPower)))
    | .copyBase => popInput (.branch present (pushTemp (pushTicks 1 (go .copyBase))) (go .restoreBase))
    | .restoreBase => popScratch (.branch isTemp (pushToken (go .restoreBase)) (putBack (go .multiply)))
    | .nextPower => popFuel (.branch present (pushCounter (go .nextPower))
        (.goto (some (.multiply, previous remaining))))
    | .scale => popScratch (.branch isCounter (pushTicks coefficient (go .scale)) (putBack (go .clearBase)))
    | .clearBase => popInput (.branch present (go .clearBase) (go .restoreInput))
    | .restoreInput => popScratch (.branch present
        (.push .input (fun m => (m.getD (.inl token)).elim id (fun _ => token)) (go .restoreInput)) (.goto none))

abbrev Symbol (source : Program) := source.tm.Γ source.tm.k₀
abbrev Key (source : Program) := Option (Option source.tm.K)

def key (source : Program) : Stack → Key source
  | .input => some (some source.tm.k₀)
  | .scratch => none
  | .fuel => some none

abbrev SetupAlphabet (source : Program) := Alphabet (FuelSimulation.program source) (Scratch (Symbol source))

def cellEquiv (source : Program) (stack : Stack) :
    Cell (Symbol source) stack ≃ SetupAlphabet source (key source stack) :=
  match stack with
  | .input => Equiv.refl _
  | .scratch => Equiv.refl _
  | .fuel => Equiv.refl _

def Statement.compile (source : Program) {Label : Type} : Statement (Symbol source) Label →
    Turing.TM2.Stmt (SetupAlphabet source) (Label ⊕ source.tm.Λ)
      (FuelSimulation.Control source × Memory (Symbol source))
  | .push k symbol next =>
    .push (key source k) (fun v => cellEquiv source k (symbol v.2)) (compile source next)
  | .pop k read next =>
    .pop (key source k) (fun v x => (v.1, read (x.map (cellEquiv source k).symm))) (compile source next)
  | .branch test yes no => .branch (fun v => test v.2) (compile source yes) (compile source no)
  | .goto label => .goto fun _ => label.elim (.inr source.tm.main) Sum.inl

/-- Preparation for the deadline `coefficient * (size + 1)^degree`. -/
def setup (source : Program) (coefficient degree : Nat) : Setup (FuelSimulation.program source) where
  Scratch := Scratch (Symbol source)
  scratchFinite := letI := source.finiteAlphabet source.tm.k₀; inferInstance
  Memory := Memory (Symbol source)
  memoryFinite := letI := source.finiteAlphabet source.tm.k₀; inferInstance
  initialMemory := none
  Phase := Label degree
  phaseFinite := inferInstance
  entry := (.save, first degree)
  statement label := (statement (source.inputSymbol false) coefficient label).compile source

def preparationBound (degree size fuel : Nat) : Nat := (6 * degree + 12) * (size + fuel + 1)

end Silmaril.Computability.UniformHaltingClock.PolynomialTally
