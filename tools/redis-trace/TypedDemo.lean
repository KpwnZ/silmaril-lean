module

import all Silmaril.Servers.Redis.Data.Hash.Defs
import Silmaril.Servers.Redis.Trace.Typed.Defs
meta import Silmaril.Servers.Redis.Trace.Typed.Defs

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.Trace.Typed (Choice)
open Data.AdmissibleHistory (Completed Request)

private def hashKey : Key := [0, 255]
private def setKey : Key := [83]
private def first : Data.Hash.Field := ([], [10])
private def second : Data.Hash.Field := ([255], [])
private def hash : Data.HashValue := ⟨[first, second], by decide, by decide⟩
private def members : Data.SetMembers := ⟨[[1], [2], [3], [4]], by decide, by decide⟩
private def initial : List (Key × Data.Value) :=
  [(hashKey, .string [7]), (hashKey, .hash hash), (setKey, .memberSet members), ([], .string [42])]

private def read : Invocation Request := ⟨10, 0, .inl (.inl (.inr (.hgetall hashKey))), 0, 3⟩
private def popOne : Invocation Request := ⟨20, 1, .inr (.spop setKey (some 1)), 1, 4⟩
private def popTwo : Invocation Request := ⟨11, 0, .inr (.spop setKey (some 2)), 2, 5⟩

private def hashReply (order : List Data.Hash.Field) : Data.Response :=
  .ok (Data.Hash.Projection.pairs.reply order)

private def popReply (sample : List Bytes) : Data.Response := .ok (.array (sample.map Data.Reply.bulk))

private def history (reverse : Bool) : Completed Request Data.Response :=
  ⟨[popTwo, read, popOne], fun id =>
    if id = 10 then hashReply (if reverse then [second, first] else [first, second])
    else if id = 20 then popReply [[1]]
    else popReply (if reverse then [[4], [2]] else [[2], [3]])⟩

private def firstChoices : List Choice :=
  [.hashOrder [first, second], .sample [[1]], .sample [[2], [3]]]

private def reversedChoices : List Choice :=
  [.hashOrder [second, first], .sample [[1]], .sample [[4], [2]]]

private def duplicateChoices : List Choice :=
  [.hashOrder [first, second], .sample [[1]], .sample [[2], [2]]]

private def observe (reverse : Bool) (schedule : List Nat) (choices : List Choice) :
    Option (List (Nat × Data.Response) × List (Option Data.Value)) :=
  (Trace.Typed.run initial (history reverse) schedule choices).map fun (log, final) =>
    (log.map fun op => (op.id, op.resp), [final setKey, final hashKey, final [], final [99]])

example : observe false [1, 1, 0] firstChoices =
    some ([(10, .ok (.array [.bulk [], .bulk [10], .bulk [255], .bulk []])),
      (20, .ok (.array [.bulk [1]])), (11, .ok (.array [.bulk [2], .bulk [3]]))],
      [some (.memberSet ⟨[[4]], by decide, by decide⟩), some (.hash hash), some (.string [42]), none]) :=
  by cbv

example : observe true [1, 1, 0] reversedChoices =
    some ([(10, .ok (.array [.bulk [255], .bulk [], .bulk [], .bulk [10]])),
      (20, .ok (.array [.bulk [1]])), (11, .ok (.array [.bulk [4], .bulk [2]]))],
      [some (.memberSet ⟨[[3]], by decide, by decide⟩), some (.hash hash), some (.string [42]), none]) :=
  by cbv

example : observe false [2, 1, 0] [.sample [[1]], .hashOrder [first, second], .sample [[2], [3]]] =
    some ([(20, popReply [[1]]), (10, hashReply [first, second]), (11, popReply [[2], [3]])],
      [some (.memberSet ⟨[[4]], by decide, by decide⟩), some (.hash hash), some (.string [42]), none]) :=
  by cbv

example : observe false [1, 1, 0] duplicateChoices = none := by cbv
example : observe false [1, 1, 0]
    [.hashOrder [first, second], .sample [[1]], .sample [[1], [3]]] = none := by cbv
example : observe false [1, 1, 0] reversedChoices = none := by cbv
example : observe false [0, 0, 0] firstChoices = none := by cbv
example : observe false [1, 1, 0] (firstChoices ++ [.sample []]) = none := by cbv

private def popStep (key : Key) (count : Int) (sample : List Bytes) :=
  Trace.Typed.stepWith (Trace.Typed.initialStore initial) (.inr (.spop key (some count))) (.sample sample)

example : (popStep setKey 0 []).map Prod.fst = some (popReply []) := by cbv
example : (popStep [99] 4 []).map Prod.fst = some (popReply []) := by cbv
example : (popStep hashKey 0 []).map (fun (reply, final) => (reply, final hashKey)) =
    some (.error .wrongType, some (.hash hash)) := by cbv
example : (popStep setKey 4 [[4], [2], [1], [3]]).map (fun (_, final) => final setKey) =
    some none := by cbv
example : popStep setKey (2 ^ 63) [] = none := by cbv

public def main : IO Unit := do
  for (label, reverse, choices) in
      [("first witnesses", false, firstChoices), ("alternate witnesses", true, reversedChoices),
        ("duplicate sample", false, duplicateChoices)] do
    match observe reverse [1, 1, 0] choices with
    | some (log, final) =>
      IO.println s!"{label}: {repr log}; final set: {repr final.head?.join}"
    | none => IO.println s!"{label}: rejected"
