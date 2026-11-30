module

public import Silmaril.X86.SqliteGetters.Guarded.Defs
import Silmaril.X86.Open9.Thms

public section

namespace Silmaril.Proofs.X86.SqliteGetters.Guarded

open Silmaril.X86
open Silmaril.X86.MemEvent (Event)
open Silmaril.X86.SqliteGetters
open Silmaril.X86.SqliteGetters.Guarded

private theorem evalSoundAux {body : Body} {anchor : Word} {m t : MState} {events : List Event}
    {path : Path} (loaded : Ext.Loaded m.memory anchor body.bytes)
    (checked : path.all (fun line => line.check body) = true)
    (success : path.eval anchor m = some (t, events)) :
    Returns body anchor path.length m t events := by
  induction path generalizing m t events with
  | nil => simp [Path.eval] at success
  | cons line tail ih =>
    obtain ⟨head, rest⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨fits, decoded⟩ := Bool.and_eq_true_iff.mp head
    simp only [Path.eval] at success
    split at success
    · rename_i pc
      split at success <;> try contradiction
      rename_i core memory executed
      split at success
      · rename_i same
        subst memory
        have step := Open9.step_of_listed loaded pc (of_decide_eq_true fits)
          (of_decide_eq_true decoded) executed
        split at success
        · rename_i plainRet
          cases tail with
          | nil =>
            simp only [List.isEmpty_nil, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at success
            obtain ⟨rfl, rfl⟩ := success
            exact .last pc head plainRet step
          | cons => contradiction
        · rename_i ordinary
          cases eval : Path.eval anchor ⟨core, m.memory⟩ tail with
          | none => simp [eval] at success
          | some result =>
            obtain ⟨final, later⟩ := result
            simp only [eval, Option.map_some, Option.some.injEq, Prod.mk.injEq] at success
            obtain ⟨rfl, rfl⟩ := success
            exact .next pc head ordinary step (ih loaded rest eval)
      · contradiction
    · contradiction

theorem evalSound {body : Body} {anchor : Word} {m t : MState} {events : List Event}
    {path : Path} {maxReads : Nat} (loaded : Ext.Loaded m.memory anchor body.bytes)
    (checked : path.check maxReads body = true) (success : path.eval anchor m = some (t, events)) :
    Returns body anchor path.length m t events :=
  evalSoundAux loaded (Bool.and_eq_true_iff.mp checked).2 success

end Silmaril.Proofs.X86.SqliteGetters.Guarded
