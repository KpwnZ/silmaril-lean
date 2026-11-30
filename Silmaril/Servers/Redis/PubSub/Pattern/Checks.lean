module

import Silmaril.Servers.Redis.PubSub.Pattern.Thms

namespace Silmaril.Servers.Redis.PubSub.Pattern.Checks

open Glob (matchBytes)

example : matchBytes [] [] = some true := by decide
example : matchBytes [0x2a, 0x2a] [] = some false := by decide
example : matchBytes [0x61, 0x2a, 0x2a] [0x61] = some true := by decide
example : matchBytes [0x2a, 0x61, 0x2a, 0x62] [0x7a, 0x61, 0x61, 0x63, 0x62] =
    some true := by decide
example : matchBytes [0x2a, 0x61, 0x2a, 0x62] [0x7a, 0x61, 0x61, 0x63] =
    some false := by decide
example : matchBytes [0x61, 0x00, 0x3f] [0x61, 0x00, 0xff] = some true := by decide
example : matchBytes [0x3f] [0xc3, 0xa9] = some false := by decide
example : matchBytes [0x61] [0x41] = some false := by decide
example : matchBytes [0x5c, 0x2a, 0x5c, 0x3f, 0x5c, 0x5b, 0x5c, 0x5c] [0x2a, 0x3f, 0x5b, 0x5c] =
    some true := by decide
example : matchBytes [0x5b, 0x7a, 0x2d, 0x61, 0x5d] [0x6b] = some true := by decide
example : matchBytes [0x5b, 0x61, 0x2d, 0x7a, 0x5d] [0xff] = some false := by decide
example : matchBytes [0x5b, 0x5e, 0x61, 0x2d, 0x63, 0x5d] [0xff] = some true := by decide
example : matchBytes [0x5b, 0x5e, 0x61, 0x2d, 0x63, 0x5d] [0x62] = some false := by decide
example : matchBytes [0x5b, 0x5c, 0x5d, 0x5c, 0x2d, 0x5d] [0x5d] = some true := by decide
example : matchBytes [0x5b, 0x00, 0xff, 0x5d] [0x00] = some true := by decide

example : ([ [0x5c], [0x5b, 0x61, 0x62], [0x5b, 0x61, 0x5c, 0x5d], [0x5b, 0x5d],
    [0x5b, 0x5e, 0x5d], [0x5b, 0x2d, 0x61, 0x62, 0x5d], [0x5b, 0x61, 0x2d, 0x5d],
    [0x5b, 0x61, 0x5e, 0x5d], [0x5b, 0x5b, 0x5d], [0x5b, 0x61, 0x2d, 0x5c, 0x7a, 0x5d],
    [0x5b, 0x7f, 0x2d, 0x81, 0x5d] ] : List Bytes).all (fun raw => (Glob.compile raw).isNone) =
    true := by decide

private def star : Glob.Name := ⟨[0x2a], by decide⟩
private def bracket : Glob.Name := ⟨[0x5b, 0x7a, 0x2d, 0x61, 0x5d, 0x3f, 0xff], by decide⟩
private def stars : Glob.Name := ⟨[0x2a, 0x2a], by decide⟩

example : Glob.Name.parse [] = some ⟨[], by decide⟩ := by decide
example : (Glob.Name.parse [0x5c]).isNone = true := by decide

private def channel : Bytes := [0x6b, 0x00, 0xff]
private def payload : Bytes := [0x00, 0xff]

private def initial : Registry 3 :=
  .ofDirect (PubSub.Registry.init fun client => if client = 2 then .resp3 else .resp2)

private def request (client : Fin 3) (command : Command) : Request 3 :=
  { client, command }

private def schedule : List (Nat × Request 3) :=
  [(5, request 1 (.psubscribe star [star, bracket])),
   (9, request 1 (.direct (.publish channel payload))),
   (7, request 1 (.direct (.unsubscribe []))),
   (2, request 1 (.direct (.subscribe channel []))),
   (8, request 2 (.direct (.subscribe channel []))),
   (11, request 2 (.psubscribe star [bracket, stars])),
   (4, { client := 2, command := .direct (.publish channel payload),
         publishOrder := fun registry channel =>
           ⟨(registry.matchingPatterns channel).reverse, (registry.matchingPatterns channel).reverse_perm⟩ }),
   (15, request 0 (.direct (.publish [] []))),
   (14, request 1 (.punsubscribe [[0x5b], star.val, star.val])),
   (13, request 1 (.direct (.unsubscribe []))),
   (20, request 1 (.direct (.publish channel []))),
   (19, request 1 (.punsubscribe [])),
   (21, { client := 2, command := .punsubscribe [],
          punsubscribeOrder := fun names => ⟨names.val.reverse, names.val.reverse_perm⟩ }),
   (25, request 2 (.direct (.publish channel []))),
   (30, request 2 (.direct (.unsubscribe [channel]))),
   (28, request 1 (.direct (.publish channel []))),
   (29, request 2 (.punsubscribe []))]

private def output (client : Fin 3) : List (List Output) :=
  (runRegistry initial schedule).1.map fun op => op.resp client

example : (output 0)[7]? = some [.direct (.integer 0)] := by decide

example : (output 1).take 4 =
    [[.array (.psubscribed star.val 1), .array (.psubscribed star.val 1),
      .array (.psubscribed bracket.val 2)],
     [.direct .publishForbidden],
     [.direct (.array (.confirmation (.unsubscribed none 2)))],
     [.direct (.array (.confirmation (.subscribed channel 3)))]] := by decide

example : (output 1)[6]? = some
    [.direct (.array (.message channel payload)), .array (.pmessage star.val channel payload),
     .array (.pmessage bracket.val channel payload)] := by decide

example : (output 2)[6]? = some
    [.direct (.integer 7), .direct (.push (.message channel payload)),
     .push (.pmessage star.val channel payload), .push (.pmessage bracket.val channel payload),
     .push (.pmessage stars.val channel payload)] := by decide

example : ((output 1).drop 8).take 4 =
    [[.array (.punsubscribed (some [0x5b]) 3), .array (.punsubscribed (some star.val) 2),
      .array (.punsubscribed (some star.val) 2)],
     [.direct (.array (.confirmation (.unsubscribed (some channel) 1)))],
     [.direct .publishForbidden],
     [.array (.punsubscribed (some bracket.val) 0)]] := by decide

example : (output 2).drop 12 =
    [[.push (.punsubscribed (some star.val) 3), .push (.punsubscribed (some bracket.val) 2),
      .push (.punsubscribed (some stars.val) 1)],
     [.direct (.integer 1), .direct (.push (.message channel []))],
     [.direct (.push (.confirmation (.unsubscribed (some channel) 0)))],
     [],
     [.push (.punsubscribed none 0)]] := by decide

example : (output 1)[15]? = some [.direct (.integer 0)] := by decide

end Silmaril.Servers.Redis.PubSub.Pattern.Checks
