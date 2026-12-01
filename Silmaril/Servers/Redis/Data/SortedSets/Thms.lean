module

public import Silmaril.Servers.Redis.Data.SortedSets.Defs
import all Silmaril.Servers.Redis.Data.SortedSets.Defs
import Silmaril.Proofs.Servers.Redis.Data.SortedSets.Frame

public section

namespace Silmaril.Servers.Redis.Data.SortedSets

theorem atomic_iff (store next : Store) (command : Command) (reply : Response) :
    atomic store command reply next ↔ step store command = (reply, next) := Iff.rfl

theorem zscore_step (store : Store) (key : Key) (member : Bytes) :
    step store (.zscore key member) =
      ((readScore store key member).map (ScoreObservation.reply ∘ ScoreObservation.single), store) := by
  simp only [step, execute]
  cases readScore store key member <;> rfl

theorem zmscore_step (store : Store) (key : Key) (member : Bytes) (more : List Bytes) :
    step store (.zmscore key member more) =
      ((readScores store key (member :: more)).map (ScoreObservation.reply ∘ ScoreObservation.multiple), store) := by
  simp only [step, execute]
  cases readScores store key (member :: more) <;> rfl

theorem zcount_store (store : Store) (key : Key) (lower upper : ScoreBound) :
    (step store (.zcount key lower upper)).2 = store := by
  simp only [step, execute]
  cases read store key <;> rfl

theorem zrem_frame (store : Store) (key other : Key) (member : Bytes) (more : List Bytes)
    (hne : other ≠ key) : (step store (.zrem key member more)).2 other = store other :=
  Proofs.Servers.Redis.Data.SortedSets.zrem_frame store key other member more hne

theorem zcount_atomic_iff (store next : Store) (key : Key) (lower upper : ScoreBound) (reply : Response) :
    atomic store (.zcount key lower upper) reply next ↔
      (step store (.zcount key lower upper)).1 = reply ∧ next = store := by
  change step store (.zcount key lower upper) = (reply, next) ↔ _
  have unchanged := zcount_store store key lower upper
  cases evaluated : step store (.zcount key lower upper); simp_all [eq_comm]

theorem zcount_missing (store : Store) (key : Key) (lower upper : ScoreBound)
    (missing : store key = none) : step store (.zcount key lower upper) = (.ok (.integer 0), store) := by
  simp [step, execute, read, missing]

theorem zcount_wrongType (store : Store) (key : Key) (lower upper : ScoreBound) (value : Value)
    (found : store key = some value) (other : ∀ sorted, value ≠ .sortedSet sorted) :
    step store (.zcount key lower upper) = (.error .wrongType, store) := by
  cases value <;> simp_all [step, execute, read]

end Silmaril.Servers.Redis.Data.SortedSets
