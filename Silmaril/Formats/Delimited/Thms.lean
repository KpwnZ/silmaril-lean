module

public import Silmaril.Formats.Delimited.Defs
import Silmaril.Proofs.Formats.Delimited.Basic

/-! # Laws of the incremental delimited-text reader

Chunking never matters, the `KBytes` adapter is the reader on the flattened bytes, and every
reachable state stays within the configured buffer bounds while consuming exactly one input
byte per `step`. Proofs: `Silmaril.Proofs.Formats.Delimited.Basic`.
-/

public section

namespace Silmaril.Formats.Delimited

/-- Feeding `a ++ b` is feeding `a`, then `b` from the resulting state. -/
theorem feed_append (cfg : Config) (s : State) (a b : List UInt8) :
    feed cfg s (a ++ b) = (feed cfg s a).bind fun p =>
      (feed cfg p.1 b).map fun q => (q.1, p.2 ++ q.2) :=
  Proofs.feed_append cfg s a b

/-- A whole-input parse is the same as feeding any two chunks and then finishing. -/
theorem parse_append (cfg : Config) (a b : List UInt8) :
    parse cfg (a ++ b) = (feed cfg .init a).bind fun p =>
      (feed cfg p.1 b).bind fun q =>
        (finish cfg q.1).map fun last => p.2 ++ q.2 ++ last.toList :=
  Proofs.parse_append cfg a b

/-- Feeding a byte tree leaf by leaf is feeding its bytes. -/
theorem feedKBytes_eq (cfg : Config) (s : State) (t : KBytes) :
    feedKBytes cfg s t = feed cfg s t.toList :=
  Proofs.feedKBytes_eq cfg s t

/-- The `KLBytes` adapter is `parse` on the raw bytes. -/
theorem parseKLBytes_eq (cfg : Config) (t : KLBytes) :
    parseKLBytes cfg t = parse cfg t.toBytes.toList :=
  Proofs.parseKLBytes_eq cfg t

theorem init_bounded (cfg : Config) : State.init.Bounded cfg := Proofs.init_bounded cfg

/-- A successful step keeps the buffers bounded and advances the offset by one byte. -/
theorem step_bounded {cfg : Config} {s s' : State} {b : UInt8} {r : Option Record}
    (h : step cfg s b = .ok (s', r)) (hb : s.Bounded cfg) :
    s'.Bounded cfg ∧ s'.offset = s.offset + 1 :=
  Proofs.step_spec h hb

/-- A successful chunk keeps the buffers bounded and advances the offset by its length. -/
theorem feed_bounded {cfg : Config} {s s' : State} {bs : List UInt8} {rs : List Record}
    (h : feed cfg s bs = .ok (s', rs)) (hb : s.Bounded cfg) :
    s'.Bounded cfg ∧ s'.offset = s.offset + bs.length :=
  Proofs.feed_spec h hb

end Silmaril.Formats.Delimited
