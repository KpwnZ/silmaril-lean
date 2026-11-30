module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read

open OpenCall (Program ScalarRel Function callExpr seq)

/-- A substituted pair of finite, read-only bodies. Intermediate copies are
discarded and a final named copy can return its loaded scalar. Both sides
use the same certified public place at each access. -/
inductive Body (allowed : Sparse.Place → Prop) (rel : ScalarRel) :
    Source.Expr → Source.Expr → Prop where
  | ret {v w : Sparse.Scalar} : rel v w → Body allowed rel (.val [v]) (.val [w])
  | read {p : Sparse.Place} {t s : Source.Expr} : allowed p → Body allowed rel t s →
      Body allowed rel (seq (.copy (.place p)) t) (seq (.copy (.place p)) s)
  | discard {v w : Sparse.Scalar} {t s : Source.Expr} : rel v w → Body allowed rel t s →
      Body allowed rel (seq (.val [v]) t) (seq (.val [w]) s)
  | last {p : Sparse.Place} : allowed p → Body allowed rel (body p) (body p)
  | bind {v w : Sparse.Scalar} : rel v w → Body allowed rel (loaded v) (loaded w)

/-- A source table lookup supplies its matching target entry and the
related substituted bodies. Each installed source call is available. -/
structure CallCertificate (target source : Program) (name : String)
    (allowed : Sparse.Place → Prop) (rel : ScalarRel) : Prop where
  installed : ∃ fnS, source name = some fnS
  related : ∀ fnS, source name = some fnS → ∃ fnT, target name = some fnT ∧
    ∀ argT argS, Body allowed rel (fnT.apply argT) (fnS.apply argS)

inductive Pending (allowed : Sparse.Place → Prop) (rel : ScalarRel) (name : String)
    (argT argS : Source.Result) : Source.Expr → Source.Expr → Prop where
  | dispatch : Pending allowed rel name argT argS (callExpr name argT) (callExpr name argS)
  | body {t s : Source.Expr} : Body allowed rel t s → Pending allowed rel name argT argS t s

/-- Either the enclosing let still contains a related body or it has
resumed the two continuations with a related discarded result. -/
inductive CallNext (allowed : Sparse.Place → Prop) (rel : ScalarRel)
    (restT restS : Source.Expr) : Thread → Thread → Prop where
  | running {t s : Source.Expr} : Body allowed rel t s →
      CallNext allowed rel restT restS (.inl (seq t restT)) (.inl (seq s restS))
  | resumed {v w : Sparse.Scalar} : rel v w →
      CallNext allowed rel restT restS (asThread restT) (asThread restS)

/-- Read every place in order and return the value loaded from the last place. -/
@[expose] def readBody (before : List Sparse.Place) (last : Sparse.Place) : Source.Expr :=
  before.foldr (fun p k => seq (.copy (.place p)) k) (body last)

@[expose] def readFunction (before : List Sparse.Place) (last : Sparse.Place) : Function :=
  ⟨"argument", readBody before last⟩

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read
