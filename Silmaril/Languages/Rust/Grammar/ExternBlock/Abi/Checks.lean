module

import all Silmaril.Languages.Rust.Grammar.ExternBlock.Abi
import Silmaril.Languages.Rust.Grammar.ExternBlock.Abi.Thms
meta import Silmaril.Languages.Rust.Grammar.ExternBlock.Abi

/-! # Exact spelling and escape checks for the extern ABI profile -/

namespace Silmaril.Languages.Rust.Grammar

example : decodeExternAbiSpelling "\"\\x43\"" = some "C" := by
  apply decodeExternAbiSpelling_iff.mpr
  exact .ordinary (.hex (hi := '4') (lo := '3') (out := 'C') (by unfold ExternAbiHexChar; decide) .close)

example : decodeExternAbiSpelling "\"\\u{43}\"" = some "C" := by
  apply decodeExternAbiSpelling_iff.mpr
  exact .ordinary (.unicode (hi := '4') (lo := '3') (out := 'C') (by unfold ExternAbiHexChar; decide) .close)

#guard [
  ("\"C\"", "C"), ("r\"C\"", "C"), ("r##\"C\"##", "C"),
  ("\"\\x43\\u{2D}unw\\x69nd\"", "C-unwind"), ("r#\"C-unwind\"#", "C-unwind"),
  ("\"cdecl\"", "cdecl"), ("r#\"cdecl\"#", "cdecl"), ("\"\\x63de\\u{63}l\"", "cdecl"),
  ("\"cdecl\\x2dunwind\"", "cdecl-unwind"), ("r\"cdecl-unwind\"", "cdecl-unwind"),
  ("r#\"\\x43\"#", "\\x43"), ("\"system\"", "system")].all fun (written, decoded) =>
    decodeExternAbiSpelling written == some decoded

#guard ["\"\\x4G\"", "\"\\x4\"", "\"\\xC3\"", "\"\\x1f\"", "\"\\u{20_}\"", "\"\\u{043}\"",
  "\"\\u{D800}\"", "\"\\u{110000}\"", "\"\\q\"", "\"\\\n C\"", "\"é\"", "c\"C\"",
  "\"C\"suffix", "r#\"C\"#suffix", "r##\"C\"#", "r#\"C\"##", "r#\"C\"a\"#"].all fun written =>
    (decodeExternAbiSpelling written).isNone

#guard [255, 256].all fun count =>
  let hashes := String.ofList (List.replicate count '#')
  let written := "r" ++ hashes ++ "\"C\"" ++ hashes
  decodeExternAbiSpelling written == (if count == 255 then some "C" else none)

end Silmaril.Languages.Rust.Grammar
