module

public import Silmaril.Elf.Corpus.SqliteLeaves.TranslationCeiling.Defs
import Silmaril.Elf.Corpus.SqliteLeaves.Thms

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteLeaves.TranslationCeiling

open Silmaril.Elf.Corpus.SqliteLeaves
open Silmaril.Elf.Corpus.SqliteLeaves.TranslationCeiling
open Silmaril.X86 (State Word)

theorem joint_le_returnCeiling (bias : Word) : bodyMatch ⊓ contractMatch ≤ returnCeiling bias := by
  rintro ⟨s, f⟩ ⟨decoded, accepted⟩ call ⟨loaded, rip, ready⟩ v observed
  change liftRoundup f = some s.expr at decoded
  change check f s.request = some .memRoundup at accepted
  have requestEq : Entry.memRoundup.request = s.request :=
    of_decide_eq_true (Option.filter_eq_some_iff.mp accepted).2
  have canonical : check f Entry.memRoundup.request = some .memRoundup := requestEq.symm ▸ accepted
  have expr := Option.some.inj (decoded.symm.trans (roundup_lift canonical))
  have value := Set.mem_singleton_iff.mp observed
  rw [expr, roundup_normalizes] at value
  refine ⟨Entry.memRoundup.final call.state call.exit, function_returns accepted loaded rip ready, ?_⟩
  simpa [Entry.final, Entry.result, State.read, State.write] using value.symm

end Silmaril.Proofs.Elf.Corpus.SqliteLeaves.TranslationCeiling
