module

public import Silmaril.Computability.UniformHaltingClock.PolynomialTally.Defs
import Silmaril.Proofs.Computability.UniformHaltingClock.PolynomialTally.Arithmetic

public section

namespace Silmaril.Proofs.Computability.UniformHaltingClock.PolynomialTally

open Silmaril.Computability
open Silmaril.Computability.UniformHaltingClock
open Silmaril.Computability.UniformHaltingClock.PolynomialTally
open Turing.TM2 (stepAux)
open Silmaril.Semantics.Operational (StepsN)

variable (source : Program)

private abbrev Physical := ∀ k : Key source, List (SetupAlphabet source k)

private def layout (original : ∀ k, List (source.tm.Γ k)) (work : Contents (Symbol source)) : Physical source :=
  let sourceContents := @Function.update _ _ source.tm.kDecidableEq original source.tm.k₀ (work .input)
  Option.rec (motive := fun k => List (SetupAlphabet source k)) (work .scratch)
    (FuelSimulation.withFuel source sourceContents (work .fuel))

private theorem readLayout (original : ∀ k, List (source.tm.Γ k)) (work : Contents (Symbol source)) (k : Stack) :
    layout source original work (key source k) = (work k).map (cellEquiv source k) := by
  cases k with
  | input =>
    change @Function.update _ (fun k => List (source.tm.Γ k)) source.tm.kDecidableEq
      original source.tm.k₀ (work .input) source.tm.k₀ = (work .input).map id
    exact (Function.update_self ..).trans (List.map_id _).symm
  | scratch | fuel => exact (List.map_id _).symm

private theorem writeLayout (coefficient degree : Nat) (original : ∀ k, List (source.tm.Γ k))
    (work : Contents (Symbol source)) (k : Stack) (value : List (Cell (Symbol source) k)) :
    @Function.update _ _ (setup source coefficient degree).program.tm.kDecidableEq
      (layout source original work) (key source k) (value.map (cellEquiv source k)) =
      layout source original (write work k value) := by
  funext j
  have unchanged (q : Key source) (hne : q ≠ key source k) :
      @Function.update _ _ (setup source coefficient degree).program.tm.kDecidableEq
        (layout source original work) (key source k) (value.map (cellEquiv source k)) q =
        layout source original work q := Function.update_of_ne hne ..
  cases k with
  | input =>
    rcases j with _ | (_ | j)
    · exact unchanged _ (fun eq => nomatch eq)
    · exact unchanged _ (fun eq => nomatch Option.some.inj eq)
    · let _ := source.tm.kDecidableEq
      by_cases same : j = source.tm.k₀
      · subst j
        exact (Function.update_self ..).trans (readLayout source original (write work .input value) .input).symm
      · have diff : (some (some j) : Key source) ≠ key source .input := by simpa [key] using same
        have originalAt (word : List (Symbol source)) :
            @Function.update _ (fun k => List (source.tm.Γ k)) source.tm.kDecidableEq
              original source.tm.k₀ word j = original j := Function.update_of_ne same ..
        exact (unchanged _ diff).trans ((originalAt (work .input)).trans (originalAt value).symm)
  | scratch =>
    cases j with
    | none => exact (Function.update_self ..).trans (List.map_id _)
    | some j => exact unchanged _ (fun eq => nomatch eq)
  | fuel =>
    rcases j with _ | (_ | j)
    · exact unchanged _ (fun eq => nomatch eq)
    · exact (Function.update_self ..).trans (List.map_id _)
    · exact unchanged _ (fun eq => nomatch Option.some.inj eq)

private def config (coefficient degree : Nat) (original : ∀ k, List (source.tm.Γ k))
    (state : FuelSimulation.Control source) (cfg : Config (Symbol source) degree) :
    (setup source coefficient degree).program.tm.Cfg :=
  ⟨some (cfg.1.elim (.inr source.tm.main) Sum.inl), (state, cfg.2.1), layout source original cfg.2.2⟩

private theorem execStmt (coefficient degree : Nat) (original : ∀ k, List (source.tm.Γ k))
    (state : FuelSimulation.Control source) (stmt : Statement (Symbol source) (Label degree))
    (memory : Memory (Symbol source)) (work : Contents (Symbol source)) :
    @stepAux _ _ _ _ (setup source coefficient degree).program.tm.kDecidableEq (stmt.compile source)
      (state, memory) (layout source original work) =
    config source coefficient degree original state (stmt.eval memory work) := by
  induction stmt generalizing memory work with
  | push k f next ih =>
    have top : cellEquiv source k (f memory) :: layout source original work (key source k) =
        ((f memory) :: work k).map (cellEquiv source k) :=
      congrArg (List.cons (cellEquiv source k (f memory))) (readLayout source original work k)
    change @stepAux _ _ _ _ (setup source coefficient degree).program.tm.kDecidableEq (next.compile source)
      (state, memory) (@Function.update _ _ (setup source coefficient degree).program.tm.kDecidableEq
        (layout source original work) (key source k) (cellEquiv source k (f memory) ::
          layout source original work (key source k))) = _
    exact (congrArg _ ((congrArg (@Function.update _ _ (setup source coefficient degree).program.tm.kDecidableEq
      (layout source original work) (key source k)) top).trans
        (writeLayout source coefficient degree original work k (f memory :: work k)))).trans (ih ..)
  | pop k f next ih =>
    have stackEq := readLayout source original work k
    have tailEq : (layout source original work (key source k)).tail = (work k).tail.map (cellEquiv source k) :=
      (congrArg List.tail stackEq).trans (by cases work k <;> rfl)
    have headEq : ((layout source original work (key source k)).head?).map (cellEquiv source k).symm =
        (work k).head? := by
      rw [stackEq]
      cases work k with
      | nil => rfl
      | cons hd tl => exact congrArg some ((cellEquiv source k).symm_apply_apply hd)
    change @stepAux _ _ _ _ (setup source coefficient degree).program.tm.kDecidableEq (next.compile source)
      (state, f (((layout source original work (key source k)).head?).map (cellEquiv source k).symm))
      (@Function.update _ _ (setup source coefficient degree).program.tm.kDecidableEq (layout source original work)
        (key source k) (layout source original work (key source k)).tail) = _
    have stacksEq := (congrArg (@Function.update _ _ (setup source coefficient degree).program.tm.kDecidableEq
      (layout source original work) (key source k)) tailEq).trans
        (writeLayout source coefficient degree original work k (work k).tail)
    exact (congrArg₂ (fun mem contents => @stepAux _ _ _ _ (setup source coefficient degree).program.tm.kDecidableEq
      (next.compile source) (state, f mem) contents) headEq stacksEq).trans (ih ..)
  | branch test yes no ihYes ihNo =>
    cases h : test memory <;> simp only [Statement.compile, Statement.eval, stepAux, h, Bool.cond_false, Bool.cond_true]
    · exact ihNo ..
    · exact ihYes ..
  | goto => rfl

private theorem liftPath (coefficient degree : Nat) (original : ∀ k, List (source.tm.Γ k))
    (state : FuelSimulation.Control source) {steps : Nat} {start final : Config (Symbol source) degree}
    (path : StepsN (Edge (source.inputSymbol false) coefficient) steps start final) :
    (setup source coefficient degree).program.Path steps
      (config source coefficient degree original state start) (config source coefficient degree original state final) := by
  induction path with
  | nil => exact .nil _
  | @cons _ start next _ edge _ ih =>
    rcases start with ⟨phase, memory, work⟩
    obtain ⟨label, eq, run⟩ := edge
    change phase = some label at eq
    subst phase
    have move : (setup source coefficient degree).program.tm.step
        (config source coefficient degree original state (some label, memory, work)) =
        some (config source coefficient degree original state next) := by
      exact congrArg some ((execStmt source coefficient degree original state _ memory work).trans
        (congrArg (config source coefficient degree original state) run))
    exact .cons move ih

private theorem originalLayout (original : ∀ k, List (source.tm.Γ k)) (fuel : List Unit) :
    layout source original (contentsOf (original source.tm.k₀) [] fuel) =
      Option.rec (motive := fun k => List (SetupAlphabet source k)) [] (FuelSimulation.withFuel source original fuel) :=
  congrArg (fun contents => Option.rec (motive := fun k => List (SetupAlphabet source k)) []
    (FuelSimulation.withFuel source contents fuel)) (@Function.update_eq_self _ _ source.tm.kDecidableEq _ _)

private theorem initialConfig (coefficient degree : Nat) (encoding : InputEncoding) (n : Nat) :
    ((setup source coefficient degree).program.machine encoding).initial n =
      config source coefficient degree ((source.machine encoding).initial n).stk (source.tm.initialState, true)
        (some (.save, first degree), none, contentsOf (((source.machine encoding).initial n).stk source.tm.k₀) [] []) := by
  let start := (source.machine encoding).initial n
  let word := (encoding.word n).map source.inputSymbol
  let make (contents : Physical source) : (setup source coefficient degree).program.tm.Cfg :=
    ⟨some (.inl (.save, first degree)), ((source.tm.initialState, true), none), contents⟩
  refine (congrArg make ?_).trans (congrArg make (originalLayout source start.stk []).symm)
  change (Turing.initList (setup source coefficient degree).program.tm word).stk = _
  funext key'
  rcases key' with _ | (_ | k)
  · rfl
  · rfl
  · by_cases onInput : k = source.tm.k₀
    · subst k
      have target : (Turing.initList (setup source coefficient degree).program.tm word).stk (key source .input) = word := by
        change (if same : key source .input = key source .input then _ else []) = _
        exact dite_eq_left rfl
      have origin : start.stk source.tm.k₀ = word := by
        change (if same : source.tm.k₀ = source.tm.k₀ then _ else []) = _
        exact dite_eq_left rfl
      exact target.trans origin.symm
    · have diff : (some (some k) : Key source) ≠ key source .input := by simpa [key] using onInput
      have target : (Turing.initList (setup source coefficient degree).program.tm word).stk (some (some k)) = [] := by
        change (if same : (some (some k) : Key source) = key source .input then _ else []) = []
        exact dite_eq_right diff
      have origin : start.stk k = [] := by
        change (if same : k = source.tm.k₀ then _ else []) = []
        exact dite_eq_right onInput
      exact target.trans origin.symm

theorem prepares (encoding : InputEncoding) (clock : PolynomialClock) :
    (setup source clock.coefficient clock.degree).Prepares encoding (ClockKind.polynomial.budget clock)
      (fun size => preparationBound clock.degree size (ClockKind.polynomial.budget clock size)) := by
  intro n
  let start := (source.machine encoding).initial n
  let word := start.stk source.tm.k₀
  have inputEq : word = (encoding.word n).map source.inputSymbol := by
    change (if same : source.tm.k₀ = source.tm.k₀ then _ else []) = _
    exact dite_eq_left rfl
  have sizeEq : word.length = encoding.size n := inputEq ▸ List.length_map _
  let fuel := clock.coefficient * (word.length + 1) ^ clock.degree
  let ticks := List.replicate fuel ()
  have fuelEq : ticks.length = ClockKind.polynomial.budget clock (encoding.size n) := by
    simp only [ticks, fuel, List.length_replicate, sizeEq, ClockKind.budget, PolynomialClock.budget]
  obtain ⟨time, memory, path, bound⟩ := prepareWord (source.inputSymbol false) clock.coefficient clock.degree
    clock.positive word
  have run := liftPath source clock.coefficient clock.degree start.stk (source.tm.initialState, true) path
  have target : config source clock.coefficient clock.degree start.stk (source.tm.initialState, true)
      (none, memory, contentsOf word [] ticks) =
      (setup source clock.coefficient clock.degree).embed (FuelSimulation.embed source start ticks) memory [] :=
    congrArg (fun (contents : Physical source) =>
      (⟨some (.inr source.tm.main), ((source.tm.initialState, true), memory), contents⟩ :
        (setup source clock.coefficient clock.degree).program.tm.Cfg))
      (originalLayout source start.stk ticks)
  refine ⟨time, FuelSimulation.embed source start ticks, memory, [], ?_, ⟨rfl, rfl, fun _ => rfl, fuelEq⟩, ?_⟩
  · exact (initialConfig source clock.coefficient clock.degree encoding n).symm ▸ target ▸ run
  · exact sizeEq ▸ bound

end Silmaril.Proofs.Computability.UniformHaltingClock.PolynomialTally
