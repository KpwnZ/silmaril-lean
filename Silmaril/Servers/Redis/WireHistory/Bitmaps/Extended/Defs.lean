module

public import Silmaril.Servers.Redis.BitmapArgv.Extended.Defs
public import Silmaril.Servers.Redis.WireHistory.Bitmaps.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.WireHistory.Bitmaps.Extended

open Data (Limits Response)
open Data.AdmissibleHistory (Outcome)

abbrev Request := Bitmaps.Request
abbrev Error := Sum Bitmaps.Error BitmapArgv.Extended.Error

/-- The new byte routes target the bitmap branch of the existing request type. -/
def decode : List Bytes → Except Error Request :=
  WireHistory.routeWith Bitmaps.decode BitmapArgv.Extended.decode id Sum.inr

inductive Parses : List Bytes → Request → Prop where
  | inherited {argv request} : Bitmaps.Parses argv request → Parses argv request
  | bitmap {argv request} : BitmapArgv.Extended.Parses argv request → Parses argv (.inr request)

abbrev decodeFrame := WireHistory.decodeFrameWith decode
abbrev decodeLog := WireHistory.decodeLogWith decode
abbrev Decodes := WireHistory.DecodesWith Parses
abbrev complete := WireHistory.completeWith (Resp := Response) decode

abbrev observedStep := Bitmaps.observedStep
abbrev atomic := Bitmaps.atomic

def wireReplay (limits : Limits) : Data.Store → List WireHistory.ClientLog →
    (Nat → Response) → List Nat → Outcome Request Response → Prop :=
  WireHistory.wireReplayWith decode (observedStep limits)

end Silmaril.Servers.Redis.WireHistory.Bitmaps.Extended
