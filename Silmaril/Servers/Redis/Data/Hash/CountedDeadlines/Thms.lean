module

public import Silmaril.Servers.Redis.Data.Hash.CountedDeadlines.Defs
import Silmaril.Proofs.Servers.Redis.Data.Hash.CountedDeadlines.Basic
import Silmaril.Proofs.Servers.Redis.Data.Hash.CountedDeadlines.Overlap

public section

namespace Silmaril.Servers.Redis.Data.Hash.CountedDeadlines

open Deadlines (Binding Fields Slot)

/-- The physical binding and its deadline are preserved for every field
outside the command's counted block. -/
theorem step_field_frame (now : Nat) (slot : Slot) (command : Command)
    (other : Bytes) (absent : other ∉ command.selects) :
    (step now slot command).2.get other = slot.get other :=
  Proofs.Servers.Redis.Data.Hash.CountedDeadlines.step_field_frame now slot command other absent

theorem step_key_frame (now : Nat) (slot : Slot) (command : Command)
    (store : Store) (key other : Key) (different : other ≠ key) :
    (stepAt now slot command store key).2 other = store other := by
  simp [stepAt, Slot.install, Store.write, different]

/-- FNX and FXX decide against the original command-time visible bindings.
They can physically remove stale entries during the precheck. -/
theorem check_original (now : Nat) (condition : Counted.Condition) (fields : Fields)
    (requested : List Field) :
    (checkCondition now condition fields requested).1 =
      match condition with
      | .unconditional => true
      | .fnx => requested.all fun entry => (liveValue now fields entry.1).isNone
      | .fxx => requested.all fun entry => (liveValue now fields entry.1).isSome :=
  Proofs.Servers.Redis.Data.Hash.CountedDeadlines.check_original now condition fields requested

/-- Immediate PXAT returns the original value once and erases the binding
before the next occurrence. The cutoff includes the command snapshot. -/
theorem hgetex_duplicate_immediate (now : Nat) (time : Timestamp) (fields : Fields)
    (field : Bytes) (binding : Binding) (found : fields.get field = some binding)
    (live : binding.expired now = false) (past : time.val ≤ now) :
    step now (.hash fields) (.hgetex (.pxat time) field [field]) =
      (.ok (.array [.bulk binding.value, .null]), .hash (fields.erase field)) :=
  Proofs.Servers.Redis.Data.Hash.CountedDeadlines.hgetex_duplicate_immediate
    now time fields field binding found live past

/-- Persistence on a deadline-free slot agrees with the option-free counted
read on replies and projected stores, including missing and wrong-type keys. -/
theorem hgetex_persist_overlap (now : Nat) (slot : Slot) (plain : NoDeadlines slot)
    (store : Store) (key : Key) (first : Bytes) (more : List Bytes) :
    stepAt now slot (.hgetex .persist first more) store key =
      Counted.step (slot.install store key) (.hgetex key first more) :=
  Proofs.Servers.Redis.Data.Hash.CountedDeadlines.hgetex_persist_overlap now slot plain store key first more

/-- KEEPTTL on a deadline-free slot preserves the counted write semantics
for all three conditions and every argument order. -/
theorem hsetex_keepTTL_overlap (now : Nat) (slot : Slot) (plain : NoDeadlines slot)
    (store : Store) (key : Key) (condition : Counted.Condition) (first : Field) (more : List Field) :
    stepAt now slot (.hsetex condition .keepTTL first more) store key =
      Counted.step (slot.install store key) (.hsetex key condition true first more) :=
  Proofs.Servers.Redis.Data.Hash.CountedDeadlines.hsetex_keepTTL_overlap
    now slot plain store key condition first more

end Silmaril.Servers.Redis.Data.Hash.CountedDeadlines
