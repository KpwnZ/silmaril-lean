module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Prefix.Defs

/-!
# The concrete post-g suffix of PLDI 2025 Example 18

The optimized target starts at the literal free. The source starts at the
literal zero store. The two head fragments model the shared evaluation context
and the same `LetPS` rule, and supply the write, free and call-exit events.
See the frozen `mutable_reorder_write_up_activated_paper.v:116–136`.
-/

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18

@[expose] def SuffixHead : Source.HeadRelation :=
  fun e s e' s' spawned => PrefixHead e s e' s' spawned ∨ BaseStep e s e' s' spawned

/-- The no-fork primitive relation used on both sides for the entire suffix. -/
@[expose] def SuffixStep : Concurrent.Step Source.Expr Source.Result Sparse.State :=
  fun s e next s' => ∃ e', Source.PrimStep SuffixHead e s e' s' [] ∧ next = asThread e'

/-- For each entry in the list, the target can step and every concrete target
step has a source match of the specified length. At the end both threads
return the empty value and the final shared-state predicate holds, in
target-to-source order. -/
@[expose] def SuffixRefines (final : Sparse.State → Sparse.State → Prop) :
    List Nat → Thread → Sparse.State → Thread → Sparse.State → Prop
  | [], t, target, s, source =>
      t = .inr (.val []) ∧ s = .inr (.val []) ∧ final target source
  | count :: remaining, .inl e, target, peer, source =>
      Concurrent.Reducible SuffixStep target e ∧
        ∀ {next target'}, SuffixStep target e next target' →
          ∃ peer' source',
            Concurrent.LocalSteps SuffixStep count peer source peer' source' ∧
            SuffixRefines final remaining next target' peer' source'
  | _ :: _, .inr _, _, _, _ => False

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
