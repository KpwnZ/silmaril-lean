module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read

open OpenCall (Program ScalarRel Function callExpr seq overwrite)

/-- Bind the child's actual scalar result in the parent before returning it.
The nested call uses ordinary dispatch inside this syntax. -/
@[expose] def nestedBind (child : Source.Expr) : Source.Expr :=
  .letE (some "nested") child (.var "nested")

/-- A substituted pair of finite bodies with certified public copies and
stores. Intermediate results are discarded and a final named copy can
return its loaded scalar. Each pair accesses the same public place. -/
inductive BodyAt (reads writes : Sparse.Place → Prop) (rel : ScalarRel) :
    Bool → Source.Expr → Source.Expr → Prop where
  | ret {depth : Bool} {v w : Sparse.Scalar} : rel v w → BodyAt reads writes rel depth (.val [v]) (.val [w])
  | read {depth : Bool} {p : Sparse.Place} {t s : Source.Expr} : reads p → BodyAt reads writes rel depth t s →
      BodyAt reads writes rel depth (seq (.copy (.place p)) t) (seq (.copy (.place p)) s)
  | discard {depth : Bool} {v w : Sparse.Scalar} {t s : Source.Expr} : rel v w → BodyAt reads writes rel depth t s →
      BodyAt reads writes rel depth (seq (.val [v]) t) (seq (.val [w]) s)
  | last {depth : Bool} {p : Sparse.Place} : reads p → BodyAt reads writes rel depth (body p) (body p)
  | bind {depth : Bool} {v w : Sparse.Scalar} : rel v w → BodyAt reads writes rel depth (loaded v) (loaded w)
  | store {depth : Bool} {p : Sparse.Place} {v w : Sparse.Scalar} {t s : Source.Expr} :
      writes p → rel v w → BodyAt reads writes rel depth t s →
      BodyAt reads writes rel depth (seq (Callee.store p v) t) (seq (Callee.store p w) s)
  | stored {depth : Bool} {t s : Source.Expr} : BodyAt reads writes rel depth t s →
      BodyAt reads writes rel depth (seq (.val [.poison]) t) (seq (.val [.poison]) s)

  | invoke {v w : Sparse.Scalar} : rel v w →
      BodyAt reads writes rel true (nestedBind (callExpr "h" (.val [v]))) (nestedBind (callExpr "h" (.val [w])))
  | child {t s : Source.Expr} : BodyAt reads writes rel false t s →
      BodyAt reads writes rel true (nestedBind t) (nestedBind s)

abbrev BodyUsing (reads writes : Sparse.Place → Prop) (rel : ScalarRel) := BodyAt reads writes rel false

abbrev Body (reads : Sparse.Place → Prop) := BodyUsing reads (fun _ => False)

/-- A source table lookup supplies its matching target entry and the
related substituted bodies. Each installed source call is available. -/
structure CallCertificateAt (target source : Program) (name : String)
    (reads writes : Sparse.Place → Prop) (rel : ScalarRel) (depth : Bool) : Prop where
  installed : ∃ fnS, source name = some fnS
  related : ∀ fnS, source name = some fnS → ∃ fnT, target name = some fnT ∧
    ∀ argT argS, BodyAt reads writes rel depth (fnT.apply argT) (fnS.apply argS)

/-- The one nested table entry is certified on related scalar arguments.
Its substituted source code is admitted for every result so the physical
safety projection can follow any selected step of the caller grammar. -/
structure ChildCertificate (target source : Program) (reads writes : Sparse.Place → Prop) (rel : ScalarRel) : Prop where
  installed : ∃ fnS, source "h" = some fnS
  related : ∀ fnS, source "h" = some fnS → ∃ fnT, target "h" = some fnT ∧
    ∀ {v w}, rel v w → BodyUsing reads writes rel (fnT.apply (.val [v])) (fnS.apply (.val [w]))
  sourceCode : ∀ fn arg, source "h" = some fn → Entry.Scheduled.Read.FiniteCodeAt true (fn.apply arg)

inductive PendingAt (reads writes : Sparse.Place → Prop) (rel : ScalarRel) (depth : Bool) (name : String)
    (argT argS : Source.Result) : Source.Expr → Source.Expr → Prop where
  | dispatch : PendingAt reads writes rel depth name argT argS (callExpr name argT) (callExpr name argS)
  | body {t s : Source.Expr} : BodyAt reads writes rel depth t s → PendingAt reads writes rel depth name argT argS t s

/-- Either the enclosing let still contains a related body or it has
resumed the two continuations with a related discarded result. -/
inductive CallNextAt (reads writes : Sparse.Place → Prop) (rel : ScalarRel) (depth : Bool)
    (restT restS : Source.Expr) : Thread → Thread → Prop where
  | running {t s : Source.Expr} : BodyAt reads writes rel depth t s →
      CallNextAt reads writes rel depth restT restS (.inl (seq t restT)) (.inl (seq s restS))
  | resumed {v w : Sparse.Scalar} : rel v w →
      CallNextAt reads writes rel depth restT restS (asThread restT) (asThread restS)

abbrev CallCertificateUsing (target source : Program) (name : String)
    (reads writes : Sparse.Place → Prop) (rel : ScalarRel) :=
  CallCertificateAt target source name reads writes rel false

abbrev PendingUsing (reads writes : Sparse.Place → Prop) (rel : ScalarRel) :=
  PendingAt reads writes rel false

abbrev CallNextUsing (reads writes : Sparse.Place → Prop) (rel : ScalarRel) :=
  CallNextAt reads writes rel false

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
