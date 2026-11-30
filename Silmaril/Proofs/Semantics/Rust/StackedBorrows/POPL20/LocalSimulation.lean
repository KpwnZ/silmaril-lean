module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.LocalSimulation.Defs
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Resource.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20

open Silmaril.Semantics.Rust.StackedBorrows.POPL20
open Iris Iris.ORA
open scoped Silmaril.Semantics.Rust.StackedBorrows.POPL20.Res

private theorem step_main {fns : FunctionEnv} {fn : FunctionDef}
    (lookup : fns["main"]? = some fn) (binders : fn.binders = []) :
    ThreadStep fns ThreadConfig.initial (.endCall (.initCall fn.body), State.initial) := by
  have subst : Expr.substArgs fn.binders [] fn.body = some fn.body := by rw [binders]; rfl
  exact .step (.context [] (.pure (.call (values := []) lookup subst)))

theorem localMain_entry {fs ft : FunctionEnv} (main : HasMain fs) (funs : SimLocalFuns fs ft) :
    ∃ es et idx,
      ThreadStep fs ThreadConfig.initial (.endCall (.initCall es), State.initial) ∧
      ThreadStep ft ThreadConfig.initial (.endCall (.initCall et), State.initial) ∧
      LocalBody fs ft (FunctionPost [0]) unit idx (.initCall es, State.initial)
        (.initCall et, State.initial) ∧
      Res.Wsat (Op.op Res.initial unit) State.initial State.initial := by
  obtain ⟨fnS, lookupS, bindersS⟩ := main
  obtain ⟨fnT, lookupT, lengths, sim⟩ := funs "main" fnS lookupS
  have bindersT : fnT.binders = [] := List.length_eq_zero_iff.mp (by
    rw [bindersS] at lengths
    exact lengths.symm)
  obtain ⟨idx, body⟩ :=
    sim unit fnS.body fnT.body [] [] State.initial State.initial .nil
      (by rw [bindersS]; rfl) (by rw [bindersT]; rfl)
  exact ⟨fnS.body, fnT.body, idx, step_main lookupS bindersS, step_main lookupT bindersT,
    body, (unit_right_id (x := Res.initial)).symm ▸ Res.wsat_initial⟩

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20
