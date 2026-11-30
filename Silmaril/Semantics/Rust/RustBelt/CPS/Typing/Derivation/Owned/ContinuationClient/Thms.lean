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

/-- The two-argument jump transfers two separate allocations in contract order. -/
theorem two_argument_jump_derived : Body "return" ["return"] [] twoArgumentJumpBody :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.two_argument_jump_derived

theorem two_argument_jump_adequate :
    adequate .NotStuck (entry (mainValue two_argument_jump_derived)) Heap.empty (fun _ _ => True) :=
  main_adequate two_argument_jump_derived

/-- The frozen empty vector is admissible with an empty owned context. -/
theorem zero_argument_jump_derived : Body "return" ["return"] [] zeroArgumentJumpBody :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.zero_argument_jump_derived

theorem zero_argument_jump_adequate :
    adequate .NotStuck (entry (mainValue zero_argument_jump_derived)) Heap.empty (fun _ _ => True) :=
  main_adequate zero_argument_jump_derived

/-- A nested continuation jumps to an earlier lexical target with both owners. -/
theorem lexical_jump_derived : Body "return" ["return"] [] lexicalJumpBody :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.lexical_jump_derived

theorem lexical_jump_adequate :
    adequate .NotStuck (entry (mainValue lexical_jump_derived)) Heap.empty (fun _ _ => True) :=
  main_adequate lexical_jump_derived

/-- The retry forwards the two-cell allocation through self, and the exit frees it. -/
theorem recursive_jump_derived : Body "return" ["return"] [] recursiveJumpBody :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.recursive_jump_derived

theorem recursive_jump_adequate :
    adequate .NotStuck (entry (mainValue recursive_jump_derived)) Heap.empty (fun _ _ => True) :=
  main_adequate recursive_jump_derived

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
