module

public import Silmaril.Servers.Redis.Data.Hash.Counted.Defs
import all Silmaril.Servers.Redis.Data.Hash.Defs

public section

namespace Silmaril.Proofs.Servers.Redis.Data.Hash.Counted

open Silmaril.Servers.Redis (Bytes Key)
open Silmaril.Servers.Redis.Data hiding execute
open Silmaril.Servers.Redis.Data.Hash.Counted

theorem execute_hgetex_agrees (store : Store) (key : Key) (first : Bytes) (more : List Bytes) :
    (execute store (.hgetex key first more)).map (fun (reply, next) => (Hash.ReplySpec.exact reply, next)) =
      Hash.execute store (.hmget key first more) := by
  cases h : store key with
  | none => simp [execute, lookup, Hash.execute, Hash.readHash, Hash.lookup, Hash.entries, h]; rfl
  | some value =>
    cases value <;>
      simp [execute, lookup, Hash.execute, Hash.readHash, Hash.lookup, Hash.entries, h] <;> rfl

theorem execute_hgetdel_store (store : Store) (key : Key) (first : Bytes) (more : List Bytes) :
    (execute store (.hgetdel key first more)).map Prod.snd =
      (Hash.execute store (.hdel key first more)).map Prod.snd := by
  cases h : store key with
  | none => simp [execute, lookup, Hash.execute, Hash.lookup, h]; rfl
  | some value =>
    cases value <;> simp [execute, lookup, Hash.execute, Hash.lookup, h] <;> rfl

theorem execute_hsetex_commit (store : Store) (key : Key) (first : Hash.Field) (more : List Hash.Field)
    (condition : Condition) (keepTTL : Bool) (entries : List Hash.Field)
    (found : lookup store key = .ok entries) (allowed : condition.allows entries (first :: more) = true) :
    (execute store (.hsetex key condition keepTTL first more)) =
      (Hash.execute store (.hmset key first more)).map (fun (_, next) => (.integer 1, next)) := by
  simp [execute, found, bind, Except.bind, allowed]

theorem execute_hsetex_unconditional (store : Store) (key : Key)
    (first : Hash.Field) (more : List Hash.Field) (keepTTL : Bool) :
    execute store (.hsetex key .unconditional keepTTL first more) =
      (Hash.execute store (.hmset key first more)).map (fun (_, next) => (.integer 1, next)) := by
  cases h : store key with
  | none => exact execute_hsetex_commit store key first more _ keepTTL [] (by simp [lookup, h]) rfl
  | some value =>
    cases value with
    | hash hash =>
      exact execute_hsetex_commit store key first more _ keepTTL hash.entries (by simp [lookup, h]) rfl
    | string | list => simp [execute, lookup, Hash.execute, Hash.lookup, h]; rfl

end Silmaril.Proofs.Servers.Redis.Data.Hash.Counted
