module

import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Simulation.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Lifecycle.Thms

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20

private def entry : Expr := ThreadConfig.initial.1

private def recursiveMain : FunctionDef :=
  ⟨[], entry, by
    simp [entry, ThreadConfig.initial, Expr.Closed, Expr.Valid, Expr.listValid]⟩

private def recursiveProgram : FunctionEnv :=
  (∅ : FunctionEnv).insert "main" recursiveMain

private theorem callMain (ctx : Context) (state : State) :
    ThreadStep recursiveProgram (ctx.plug entry, state)
      (ctx.plug (.endCall (.initCall entry)), state) :=
  .step (.context ctx (.pure
    (.call (fn := recursiveMain) (values := []) (by simp [recursiveProgram]) rfl)))

private theorem startMain (ctx : Context) (state : State) :
    ThreadStep recursiveProgram (ctx.plug (.endCall (.initCall entry)), state)
      (Context.plug (.endCall :: ctx) entry, state.initCall.2) :=
  .step (.context (.endCall :: ctx) (.memory (.initCall entry .initCall)))

-- An execution can keep calling main even as its state and evaluation context grow.
private theorem recursiveMainDiverges : BehavesProgram recursiveProgram .infinite := by
  refine Behaves.coinduct recursiveProgram
    (fun config obs => ∃ ctx : Context, ∃ state : State,
      config = (ctx.plug entry, state) ∧ obs = .infinite)
    ?_ ThreadConfig.initial .infinite ⟨[], State.initial, rfl, rfl⟩
  rintro _ _ ⟨ctx, state, rfl, rfl⟩
  exact .inr (.inr ⟨_, _, .single (callMain ctx state), startMain ctx state,
    ⟨.endCall :: ctx, state.initCall.2, rfl, rfl⟩, rfl⟩)

private def place : Result := .place ⟨⟨0⟩, 0⟩ .untagged (.fixedSize 1)

example : Behaves (∅ : FunctionEnv) (place.toExpr, State.initial) (.returned place) :=
  .returned _ .refl rfl

private theorem unplugVar (ctx : Context) (hole : Expr) {name : String}
    (eq : ctx.plug hole = .var name) : ctx = [] ∧ hole = .var name := by
  induction ctx generalizing hole with
  | nil => exact ⟨rfl, eq⟩
  | cons item rest ih =>
    have impossible := (ih (item.plug hole) eq).2
    cases item <;> cases impossible

private theorem freeVariableStuck (name : String) :
    Stuck (∅ : FunctionEnv) (.var name, State.initial) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨result, ret⟩
    cases ret
  · rintro ⟨⟨_, _⟩, ⟨prim⟩⟩
    generalize eq : Expr.var name = redex at prim
    cases prim with
    | context ctx head =>
      obtain ⟨rfl, hole⟩ := unplugVar ctx _ eq.symm
      cases head with
      | pure pureStep => cases pureStep <;> cases hole
      | memory memoryStep => cases memoryStep <;> cases hole

-- The frozen stuck clause admits both a result and the infinite observation.
example : Behaves (∅ : FunctionEnv) (.var "unbound", State.initial) (.returned place) :=
  .stuck _ .refl (freeVariableStuck "unbound")

example : Behaves (∅ : FunctionEnv) (.var "unbound", State.initial) .infinite := by
  have dead := freeVariableStuck "unbound"
  have sim : GlobalSim ∅ recursiveProgram 0 (.var "unbound", State.initial)
      ThreadConfig.initial :=
    .intro _ _ fun safe _ _ => ((safe _ .refl).elim dead.1 dead.2).elim
  exact adequacyClassical (stuckDecidable_of_excludedMiddle Classical.em _) sim
    State.initial_wf State.initial_wf recursiveMainDiverges

end Silmaril.Semantics.Rust.StackedBorrows.POPL20
