module
public import Silmaril.Formats.Sqlite.Locking.Defs
import Silmaril.Proofs.Formats.Sqlite.Locking

/-! # Lock-level exclusion follows from the byte ranges

* `conflicts_iff`: two holders' record locks conflict exactly when
  `lockingv3.html` calls their levels incompatible. The compatibility table is
  derived from the byte ranges, not assumed.
* `reachable_compatible`, `reachable_one_writer`,
  `reachable_exclusive_alone`: in every state reachable by `unixLock` and
  `posixUnlock` steps, levels are pairwise compatible, so there is at most one
  holder at `RESERVED` or above and an `EXCLUSIVE` holder is alone.
* `shared_blocked_iff`: a new `SHARED` lock is refused exactly while another
  connection is at `PENDING` or `EXCLUSIVE`; that is what `PENDING` is for.
* `held_in_lockBytePage`: every rollback lock is on the database file and
  inside `PENDING_BYTE_PAGE` for every page size 512 … 65536.
* `shm_db_disjoint`: WAL locks (on `-shm`) never conflict with rollback locks
  (on the database file). -/
public section
namespace Silmaril.Formats.Sqlite.Locking

theorem conflicts_iff (h k : Hold) : h.conflicts k = !compatible h.level k.level :=
  Proofs.Formats.Sqlite.Locking.conflicts_iff h k

theorem conflicts_comm (a b : ByteLock) : a.conflicts b = b.conflicts a :=
  Proofs.Formats.Sqlite.Locking.conflicts_comm a b

theorem reachable_compatible {ι : Type} [DecidableEq ι] {s : State ι} (h : Reachable s) {i j : ι}
    (hij : i ≠ j) : compatible (s i).level (s j).level = true :=
  Proofs.Formats.Sqlite.Locking.reachable_compatible h hij

theorem reachable_one_writer {ι : Type} [DecidableEq ι] {s : State ι} (h : Reachable s) {i j : ι}
    (hij : i ≠ j) (hi : 2 ≤ (s i).level.rank) : (s j).level.rank < 2 :=
  Proofs.Formats.Sqlite.Locking.reachable_one_writer h hij hi

theorem reachable_exclusive_alone {ι : Type} [DecidableEq ι] {s : State ι} (h : Reachable s)
    {i j : ι} (hij : i ≠ j) (hi : (s i).level = .exclusive) : (s j).level = .none :=
  Proofs.Formats.Sqlite.Locking.reachable_exclusive_alone h hij hi

theorem shared_blocked_iff {ι : Type} [DecidableEq ι] (s : State ι) (i : ι) :
    (∀ j, j ≠ i → ∀ a ∈ [pendingRead, sharedRead], ∀ b ∈ held (s j), a.conflicts b = false) ↔
      ∀ j, j ≠ i → (s j).level ≠ .pending ∧ (s j).level ≠ .exclusive :=
  Proofs.Formats.Sqlite.Locking.shared_blocked_iff s i

theorem held_in_lockBytePage (h : Hold) : ∀ l ∈ held h, l.file = .db ∧
    ∀ o, l.start ≤ o → o < l.start + l.len → ∀ k, 9 ≤ k → k ≤ 16 →
      o / 2 ^ k + 1 = lockBytePage (2 ^ k) :=
  Proofs.Formats.Sqlite.Locking.held_in_lockBytePage h

theorem shm_slots_distinct (a b : WalLock) (h : a.slot = b.slot) : a = b :=
  Proofs.Formats.Sqlite.Locking.shm_slots_distinct a b h

theorem shm_db_disjoint (a : WalLock) (m : Mode) (h : Hold) :
    ∀ l ∈ held h, (a.byteLock m).conflicts l = false :=
  Proofs.Formats.Sqlite.Locking.shm_db_disjoint a m h

end Silmaril.Formats.Sqlite.Locking
