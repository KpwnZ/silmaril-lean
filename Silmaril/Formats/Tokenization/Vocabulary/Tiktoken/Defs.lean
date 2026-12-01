module

public import Silmaril.Formats.Tokenization.Vocabulary.Defs

/-! # Tiktoken vocabulary fixtures

These rows are transcribed from the named upstream encodings at tiktoken
0.12.0. See `docs/projects/tokenization/tiktoken-vocabulary.md` for the audit.
Each parent is a checked finite slice of its encoding.
-/

@[expose] public section

namespace Silmaril.Formats.Tokenization.Vocabulary.Tiktoken

open Literal (utf8)

/-- The rank in the upstream artifact is also the original ordinary token ID. -/
structure Mergeable where
  bytes : Bytes
  rank : Nat

def Mergeable.toRow (entry : Mergeable) : Nat × Row :=
  (entry.rank, .spelled .ordinary entry.bytes)

structure NamedSpecial where
  marker : String
  id : Nat

def NamedSpecial.toRow (entry : NamedSpecial) : Nat × Row :=
  (entry.id, .spelled .special (utf8 entry.marker))

def cl100kMergeable : List Mergeable :=
  [⟨[0x68], 71⟩, ⟨[0x68, 0x65], 383⟩,
   ⟨[0xe2, 0x82], 16275⟩, ⟨[0xac], 105⟩, ⟨[0xe2, 0x82, 0xac], 15406⟩]

def cl100kSpecials : List NamedSpecial :=
  [⟨"<|endoftext|>", 100257⟩, ⟨"<|endofprompt|>", 100276⟩]

def o200kMergeable : List Mergeable :=
  [⟨[0x68], 71⟩, ⟨[0x68, 0x65], 273⟩,
   ⟨[0xe2, 0x82], 38207⟩, ⟨[0xac], 105⟩, ⟨[0xe2, 0x82, 0xac], 5087⟩]

def o200kSpecials : List NamedSpecial :=
  [⟨"<|endoftext|>", 199999⟩, ⟨"<|endofprompt|>", 200018⟩]

def cl100kParent : Compiled :=
  (Compiled.ofRows? (cl100kMergeable.map Mergeable.toRow ++
    cl100kSpecials.map NamedSpecial.toRow)).get (by decide)

def o200kParent : Compiled :=
  (Compiled.ofRows? (o200kMergeable.map Mergeable.toRow ++
    o200kSpecials.map NamedSpecial.toRow)).get (by decide)

/-- Keep the two UTF-8 fragments and the end-of-text marker from the parent slice. -/
def cl100kRestriction : Compiled :=
  (Compiled.ofRows? (cl100kParent.catalog.rows.filter fun row =>
    [16275, 105, 100257].contains row.1)).get (by decide)

/-- Keep the two UTF-8 fragments and the end-of-text marker from the parent slice. -/
def o200kRestriction : Compiled :=
  (Compiled.ofRows? (o200kParent.catalog.rows.filter fun row =>
    [38207, 105, 199999].contains row.1)).get (by decide)

end Silmaril.Formats.Tokenization.Vocabulary.Tiktoken

end
