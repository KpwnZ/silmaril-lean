module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation

/-- The exact activation heads. The copy reads the caller's local cell, the
write uses the protected location, and dereference and let are pure. -/
inductive TraceHead (program : OpenCall.Program) (cell : Sparse.Place)
    (loc : Location) : Source.HeadRelation where
  | copy {s s' : Sparse.State} {v : Sparse.Value} :
      Source.CopyBindHead (.copy (.place cell)) s (.val v) s' [] →
      TraceHead program cell loc (.copy (.place cell)) s (.val v) s' []
  | deref {s : Sparse.State} {l : Location} {tag : Sparse.NumericTag} {size : Nat} :
      TraceHead program cell loc (.deref (.val [.pointer l tag]) size) s (.place ⟨l, tag, size⟩) s []
  | write {s s' : Sparse.State} {p : Sparse.Place} {v : Sparse.Scalar} :
      p.location = loc →
      OpenCall.Head program (.write (.place p) (.val [v])) s (.val [.poison]) s' [] →
      TraceHead program cell loc (.write (.place p) (.val [v])) s (.val [.poison]) s' []
  | bind {s : Sparse.State} {binder : Option String} {rhs body : Source.Expr}
      {result : Source.Result} :
      rhs.toResult = some result →
      TraceHead program cell loc (.letE binder rhs body) s (body.bindResult binder result) s []

/-- Each residual activation still uses the original evaluation contexts
and reductions, with the two concrete access sites recorded. -/
@[expose] def TraceStep (program : OpenCall.Program) (cell : Sparse.Place)
    (loc : Location) : OpenCall.LeafStep :=
  fun s e next s' => ∃ e', Source.PrimStep (TraceHead program cell loc) e s e' s' [] ∧ next = asThread e'

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation
