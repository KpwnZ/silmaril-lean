module

public import Silmaril.Servers.Redis.FoundationArgv.Defs
public import Silmaril.Servers.Redis.WireHistory.Strings.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.WireHistory.Foundation

open Data (Limits Response)
open Data.AdmissibleHistory (Outcome)

abbrev Request := Strings.Request
abbrev Error := Sum Strings.Error FoundationArgv.Error

/-- Foundation operations already inhabit the typed List/foundation branch. -/
abbrev ofFoundation (request : Data.Command) : Request :=
  .inl (WireHistory.ofList (.inl request))

def decode : List Bytes → Except Error Request :=
  WireHistory.routeWith Strings.decode FoundationArgv.decode id ofFoundation

inductive Parses : List Bytes → Request → Prop where
  | inherited {argv request} : Strings.Parses argv request → Parses argv request
  | foundation {argv request} : FoundationArgv.Parses argv request →
      Parses argv (ofFoundation request)

abbrev decodeFrame := WireHistory.decodeFrameWith decode
abbrev decodeLog := WireHistory.decodeLogWith decode
abbrev Decodes := WireHistory.DecodesWith Parses
abbrev complete := WireHistory.completeWith (Resp := Response) decode

abbrev observedStep := Strings.observedStep
abbrev atomic := Strings.atomic

/-- Replay records concrete replies at the original slot IDs. -/
def wireReplay (limits : Limits) : Data.Store → List WireHistory.ClientLog →
    (Nat → Response) → List Nat → Outcome Request Response → Prop :=
  WireHistory.wireReplayWith decode (observedStep limits)

end Silmaril.Servers.Redis.WireHistory.Foundation
