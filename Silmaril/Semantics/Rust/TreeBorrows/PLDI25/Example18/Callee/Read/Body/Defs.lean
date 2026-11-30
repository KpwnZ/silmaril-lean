module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read

open OpenCall (Program ScalarRel Function callExpr seq overwrite)

/-- A substituted pair of finite bodies with certified public copies and
stores. Intermediate results are discarded and a final named copy can
return its loaded scalar. Each pair accesses the same public place. -/
inductive BodyUsing (reads writes : Sparse.Place → Prop) (rel : ScalarRel) :
    Source.Expr → Source.Expr → Prop where
  | ret {v w : Sparse.Scalar} : rel v w → BodyUsing reads writes rel (.val [v]) (.val [w])
  | read {p : Sparse.Place} {t s : Source.Expr} : reads p → BodyUsing reads writes rel t s →
      BodyUsing reads writes rel (seq (.copy (.place p)) t) (seq (.copy (.place p)) s)
  | discard {v w : Sparse.Scalar} {t s : Source.Expr} : rel v w → BodyUsing reads writes rel t s →
      BodyUsing reads writes rel (seq (.val [v]) t) (seq (.val [w]) s)
  | last {p : Sparse.Place} : reads p → BodyUsing reads writes rel (body p) (body p)
  | bind {v w : Sparse.Scalar} : rel v w → BodyUsing reads writes rel (loaded v) (loaded w)
  | store {p : Sparse.Place} {v w : Sparse.Scalar} {t s : Source.Expr} :
      writes p → rel v w → BodyUsing reads writes rel t s →
      BodyUsing reads writes rel (seq (Callee.store p v) t) (seq (Callee.store p w) s)
  | stored {t s : Source.Expr} : BodyUsing reads writes rel t s →
      BodyUsing reads writes rel (seq (.val [.poison]) t) (seq (.val [.poison]) s)

abbrev Body (reads : Sparse.Place → Prop) := BodyUsing reads (fun _ => False)

/-- A source table lookup supplies its matching target entry and the
related substituted bodies. Each installed source call is available. -/
structure CallCertificateUsing (target source : Program) (name : String)
    (reads writes : Sparse.Place → Prop) (rel : ScalarRel) : Prop where
  installed : ∃ fnS, source name = some fnS
  related : ∀ fnS, source name = some fnS → ∃ fnT, target name = some fnT ∧
    ∀ argT argS, BodyUsing reads writes rel (fnT.apply argT) (fnS.apply argS)

inductive PendingUsing (reads writes : Sparse.Place → Prop) (rel : ScalarRel) (name : String)
    (argT argS : Source.Result) : Source.Expr → Source.Expr → Prop where
  | dispatch : PendingUsing reads writes rel name argT argS (callExpr name argT) (callExpr name argS)
  | body {t s : Source.Expr} : BodyUsing reads writes rel t s → PendingUsing reads writes rel name argT argS t s

/-- Either the enclosing let still contains a related body or it has
resumed the two continuations with a related discarded result. -/
inductive CallNextUsing (reads writes : Sparse.Place → Prop) (rel : ScalarRel)
    (restT restS : Source.Expr) : Thread → Thread → Prop where
  | running {t s : Source.Expr} : BodyUsing reads writes rel t s →
      CallNextUsing reads writes rel restT restS (.inl (seq t restT)) (.inl (seq s restS))
  | resumed {v w : Sparse.Scalar} : rel v w →
      CallNextUsing reads writes rel restT restS (asThread restT) (asThread restS)

abbrev CallCertificate (target source : Program) (name : String) (reads : Sparse.Place → Prop) :=
  CallCertificateUsing target source name reads (fun _ => False)

abbrev Pending (reads : Sparse.Place → Prop) := PendingUsing reads (fun _ => False)

abbrev CallNext (reads : Sparse.Place → Prop) := CallNextUsing reads (fun _ => False)

/-- Physical state effect of a selected callee reduction. -/
inductive AccessEffect (writes : Sparse.Place → Prop) (rel : ScalarRel) (t s : Sparse.State) :
    Sparse.State → Sparse.State → Prop where
  | pure : AccessEffect writes rel t s t s
  | store {p : Sparse.Place} {v w : Sparse.Scalar} : writes p → rel v w →
      AccessEffect writes rel t s (overwrite t p.location v) (overwrite s p.location w)

/-- Read every place in order and return the value loaded from the last place. -/
@[expose] def readBody (before : List Sparse.Place) (last : Sparse.Place) : Source.Expr :=
  before.foldr (fun p k => seq (.copy (.place p)) k) (body last)

@[expose] def readFunction (before : List Sparse.Place) (last : Sparse.Place) : Function :=
  ⟨"argument", readBody before last⟩

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read
