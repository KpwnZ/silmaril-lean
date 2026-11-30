module

public import Silmaril.Logic.Smt.Euf.Finite.Defs
import Silmaril.Proofs.Logic.Smt.Euf.Finite.Policy
import Silmaril.Proofs.Logic.Smt.Euf.Finite.Saturate

public section

namespace Silmaril.Logic.Smt.Euf.Finite

variable {U : Type} {A : Uflia.Signature U}

section
variable [DecidableEq U]

/-- A symbol matcher that accepts self-comparisons induces decidable equality on packed ground terms. -/
@[nospecialize] def nodeDecidableEq (ops : OpMatch A) (self : MatchesSelf ops) : DecidableEq (Node A) :=
  Proofs.Logic.Smt.Euf.Finite.nodeDecidableEq ops self

/-- The finite fuel bound suffices to reach a fixed point. -/
theorem table_fixed [DecidableEq (Node A)] (ops : OpMatch A) (p : Problem A) :
    round ops (support p).toFinset (p.equalities.map endpoints).toFinset (table ops p) =
      table ops p :=
  Proofs.Logic.Smt.Euf.Finite.table_fixed ops p

/-- Global Egg closure between represented terms is decided by the finite table. -/
theorem mem_table_iff [DecidableEq (Node A)] (ops : OpMatch A) (self : MatchesSelf ops)
    (p : Problem A) {s : Uflia.SortCode U} {a b : Term A s}
    (ha : (⟨s, a⟩ : Node A) ∈ support p) (hb : (⟨s, b⟩ : Node A) ∈ support p) :
    (⟨s, a⟩, ⟨s, b⟩) ∈ table ops p ↔ Closure p.equalities a b :=
  Proofs.Logic.Smt.Euf.Finite.mem_table_iff ops self p ha hb

/-- Decide a conjunction in the pure user-sort fragment. Model existence is
a proposition in the existing SMT semantics. -/
@[nospecialize] def solve (ops : OpMatch A) (self : MatchesSelf ops) (p : Problem A)
    (pure : p.UsesUserSorts) : Result p :=
  Proofs.Logic.Smt.Euf.Finite.solve ops self p pure

end

variable {p : Problem A}

/-- Feed checked conflict evidence to consumers of the declarative EUF bridge. -/
theorem conflict_collapsed (i : Fin p.disequalities.length)
    (h : Closure p.equalities p.disequalities[i].lhs p.disequalities[i].rhs) : p.Collapsed :=
  ⟨p.disequalities[i], List.getElem_mem _, h⟩

end Silmaril.Logic.Smt.Euf.Finite
