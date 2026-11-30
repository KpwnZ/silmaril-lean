module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.ContinuationClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationContinuationClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

open Iris.ProgramLogic

/-- The closed derivation transfers an initialized whole box across the local jump. -/
theorem local_jump_derived : Body "return" ["return"] [] localJumpBody :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.local_jump_derived

def localJumpMain : Value := mainValue local_jump_derived

/-- The syntactic client gives empty-heap adequacy through the owned bridge. -/
theorem local_jump_adequate :
    adequate .NotStuck (entry localJumpMain) Heap.empty (fun _ _ => True) :=
  main_adequate local_jump_derived

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
