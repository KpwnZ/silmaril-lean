module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Aliases

open OpenCall (seq)

/-- The post-retag allocation shape and the ordinary Reserved caller world. -/
structure Reserved (m : Model) (target source : Sparse.State) : Prop where
  world : Callee.World m.allowed m.scalarRel m.view m.owners m.call m.tag m.cell.location
    m.loc (.reserved false) target source
  targetWF : Source.StateWF target
  size : m.cell.size = 1
  cleanup : LocalCleanup target source m.loc m.cell.location m.cell.tag
  targetTree : Activation.CousinAllocation target m.loc m.root m.via m.call
  sourceTree : Activation.CousinAllocation source m.loc m.root m.via m.call

@[expose] def nextCallExpr (m : Model) (target : Bool) : Source.Expr :=
  if target then m.atGT else m.atGS

@[expose] def activationValue (target : Bool) : Int := if target then 0 else 10

@[expose] def afterCopy (m : Model) (target : Bool) : Source.Expr :=
  seq (.write (.deref (.val [.pointer m.loc m.via]) 1) (.val [.integer (activationValue target)]))
    (nextCallExpr m target)

@[expose] def atStore (m : Model) (target : Bool) : Source.Expr :=
  seq (Callee.store ⟨m.loc, m.via, 1⟩ (.integer (activationValue target))) (nextCallExpr m target)

@[expose] def afterStore (m : Model) (target : Bool) : Source.Expr :=
  seq (.val [.poison]) (nextCallExpr m target)

/-- The aliased prefix and each concrete activation redex lead into the
existing phase machine once the write result has been discarded. -/
inductive Phase (m : Model) : Slot → Slot → Prop where
  | reserved {eT eS : Source.Expr} {t s : Sparse.State} :
      Callee.Pending m.allowed m.scalarRel m.resultRel eT eS →
      Reserved m t s → Phase m (.inl (seq eT m.restFT), t) (.inl (seq eS m.restFS), s)
  | copy {t s : Sparse.State} :
      Reserved m t s → Phase m (.inl m.restFT, t) (.inl m.restFS, s)
  | deref {t s : Sparse.State} :
      Reserved m t s → Phase m (.inl (afterCopy m true), t) (.inl (afterCopy m false), s)
  | write {t s : Sparse.State} :
      Reserved m t s → Phase m (.inl (atStore m true), t) (.inl (atStore m false), s)
  | discard {t s : Sparse.State} :
      Active m t s → Phase m (.inl (afterStore m true), t) (.inl (afterStore m false), s)
  | later {t s : Slot} :
      PhaseScheduler.Phase m t s → Phase m t s

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Aliases
