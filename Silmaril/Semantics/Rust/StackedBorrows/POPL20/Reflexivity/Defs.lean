module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.LocalSimulation.Defs

/-!
# POPL 2020 modular simulation and well-formed code

See frozen [`instance.v`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/sim/instance.v#L23-85)
and [`refl.v`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/sim/refl.v#L14-40).
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20

def SimLocalFunsLookup (fs ft : FunctionEnv) : Prop :=
  ∀ (name : String) fnS, fs[name]? = some fnS → ∃ fnT,
    ft[name]? = some fnT ∧ fnS.binders.length = fnT.binders.length

def SimModFun (fnS fnT : FunctionDef) : Prop :=
  ∀ fs ft, SimLocalFunsLookup fs ft → SimLocalFun fs ft fnS fnT

def SimModFuns (fs ft : FunctionEnv) : Prop :=
  ∀ (name : String) fnS, fs[name]? = some fnS → ∃ fnT,
    ft[name]? = some fnT ∧ fnS.binders.length = fnT.binders.length ∧ SimModFun fnS fnT

mutual

/-- Syntax with allowed value and place literals. Administrative calls are
introduced by the operational semantics. -/
def Expr.Literals (value : Value → Prop) (place : Tag → Prop) : Expr → Prop
  | .value v => value v
  | .var _ | .alloc _ => True
  | .place _ tag _ => place tag
  | .initCall _ | .endCall _ => False
  | .call e es | .case e es => e.Literals value place ∧ Expr.listLiterals value place es
  | .deref e _ | .ref e | .copy e | .free e | .retag e _ _ _ => e.Literals value place
  | .proj l r | .conc l r | .binOp _ l r | .letE _ l r | .write l r =>
    l.Literals value place ∧ r.Literals value place
termination_by structural e => e

def Expr.listLiterals (value : Value → Prop) (place : Tag → Prop) : List Expr → Prop
  | [] => True
  | e :: es => e.Literals value place ∧ Expr.listLiterals value place es
termination_by structural es => es

end

/-- Frozen `expr_wf` excludes literal pointers, places and administrative calls. -/
def Expr.CodeWf (e : Expr) : Prop :=
  e.Literals (fun v => ∀ base tag, Scalar.ptr base tag ∉ v) (fun _ => False)

def ProgramWf (fns : FunctionEnv) : Prop :=
  HasMain fns ∧ ∀ (name : String) fn, fns[name]? = some fn → fn.body.CodeWf

end Silmaril.Semantics.Rust.StackedBorrows.POPL20
