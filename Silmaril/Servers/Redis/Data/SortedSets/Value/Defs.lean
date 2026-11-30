module

public import Init.Data.Float.Model.Float
public import Silmaril.Servers.Redis.Syntax.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.Data.SortedSets

/-- Non-NaN IEEE binary64 data. The logical observation identifies the two zeros:
Redis can preserve the sign in a B+ tree and erase it in a listpack. -/
structure Score where
  bits : UInt64
  nonNaN : (Float.Model.ofBits bits).isNaN = false
  canonicalZero : bits ≠ 0x8000000000000000
  deriving DecidableEq, BEq, Repr

/-- Admit decoded bits. Redis's byte-to-binary64 parsers are outside this operation. -/
def Score.ofBits? (bits : UInt64) : Option Score :=
  if hz : bits = 0x8000000000000000 then
    some ⟨0, by decide, by decide⟩
  else if hn : (Float.Model.ofBits bits).isNaN = false then
    some ⟨bits, hn, hz⟩
  else none

def Score.less (a b : Score) : Bool :=
  (Float.Model.ofBits a.bits).lt (Float.Model.ofBits b.bits)

/-- Binary64 addition with round-to-nearest, ties-to-even. Opposite infinities
produce NaN and give `none`. Finite overflow can produce an infinity. -/
def Score.add? (a b : Score) : Option Score :=
  ofBits? ((Float.Model.ofBits a.bits).add (Float.Model.ofBits b.bits)).toBits

structure Entry where
  member : Bytes
  score : Score
  deriving DecidableEq, Repr

/-- An extant sorted-set key. The entry list represents a member-to-score map.
Commands with ordered results sort by score and then by unsigned member bytes. -/
structure SortedSet where
  entries : List Entry
  nonempty : entries ≠ []
  unique : (entries.map Entry.member).Nodup
  deriving DecidableEq, Repr

end Silmaril.Servers.Redis.Data.SortedSets

end
