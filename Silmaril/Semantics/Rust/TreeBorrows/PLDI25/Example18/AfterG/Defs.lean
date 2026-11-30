module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Suffix.Defs

/-!
# The post-g pointer load in PLDI 2025 Example 18

`mutable_reorder_write_up_activated_paper.v:112–127` resumes the source at
`Deref (Copy (Place x))` in the write's place operand. The target resumes at
its literal free. The copy uses the checked `CopyBS`/`CopyIS` composition.
`expr_semantics.v:458–459` turns the resulting literal pointer into a place.
-/

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18

inductive LoadHead : Source.HeadRelation where
  | copyBind {e s e' s' spawned} :
      Source.CopyBindHead e s e' s' spawned → LoadHead e s e' s' spawned
  | derefPS {s : Sparse.State} {loc : Location} {tag : Sparse.NumericTag} {size : Nat} :
      LoadHead (.deref (.val [.pointer loc tag]) size) s (.place ⟨loc, tag, size⟩) s []

/-- The source can reduce the pointer operand and then enter the checked
suffix, under the same no-fork primitive interface. -/
@[expose] def AfterGStep : OpenCall.LeafStep :=
  fun s e next s' => SuffixStep s e next s' ∨
    ∃ e', Source.PrimStep LoadHead e s e' s' [] ∧ next = asThread e'

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
