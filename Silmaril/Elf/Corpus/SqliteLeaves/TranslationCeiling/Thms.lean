module

public import Silmaril.Elf.Corpus.SqliteLeaves.TranslationCeiling.Defs
import Silmaril.Proofs.Elf.Corpus.SqliteLeaves.TranslationCeiling.Return

public section

namespace Silmaril.Elf.Corpus.SqliteLeaves.TranslationCeiling

open Silmaril.Semantics.TranslationCeiling (SoundOn)
open Silmaril.X86 (Word)

/-- Both syntactic checks together establish the fixed return observation. -/
theorem joint_le_returnCeiling (bias : Word) : bodyMatch ⊓ contractMatch ≤ returnCeiling bias :=
  Proofs.Elf.Corpus.SqliteLeaves.TranslationCeiling.joint_le_returnCeiling bias

theorem joint_soundOn (bias : Word) :
    SoundOn (callProfile bias) (returnCeiling bias) (bodyMatch ⊓ contractMatch) :=
  inf_le_right.trans (joint_le_returnCeiling bias)

end Silmaril.Elf.Corpus.SqliteLeaves.TranslationCeiling
