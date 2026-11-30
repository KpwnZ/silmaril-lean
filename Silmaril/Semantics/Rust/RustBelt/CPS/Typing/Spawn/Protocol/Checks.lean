module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Protocol.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.CallOnce.Checks

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.ProgramLogic
open Operational (Location)
open Packed (boolPacked)

variable {GF : BundledGFunctors} [TypeG GF] [TokenG GF]
local bi (IProp GF)

/-- Start the protocol from initialized cells, run the existing actual
`call_once` fork on a full boxed Boolean, and publish its returned box
via frozen `finish`. The parent gets the join handle and its frame. -/
theorem fork_bool_call_once_publish (E : ExternalCtx) (parent : NaInvPoolName)
    (arg c : Location) (frame : IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own parent ⊤ -∗
      packedBox (boolPacked (GF := GF)) parent [.lit (.loc arg)] -∗
      mapsto c 1 (completionValue false) -∗ mapsto (c.shift 1) 1 (.lit .poison) -∗
      freeable c 1 2 -∗ frame -∗
      WP (Expr.fork (callValues boolCallOnce (Vector.singleton (.lit (.loc arg)))
        (spawnFinishCont finishFn (.lit (.loc c)))))
        {{ w, ⌜w = .lit .poison⌝ ∗ NonAtomicInvariant.own parent ⊤ ∗
          joinHandle c (fun r => packedBox boolPacked parent [r]) ∗ frame }} := by
  let result := fun r => packedBox (boolPacked (GF := GF)) parent [r]
  iintro #HLft #HE Hparent Harg Hflag Hdata Hfree Hframe
  iapply fupd_wp
  imod alloc_spawn_protocol ⊤ c (.lit .poison) result $$ Hflag Hdata Hfree with ⟨Hfinish, Hjoin⟩
  imodintro
  iapply fork_bool_call_once E parent arg finishFn (.lit (.loc c))
    (iprop(joinHandle c result ∗ frame)) $$ HLft HE Hparent Harg [Hfinish] [Hjoin Hframe]
  · iapply finish_result_publication boolPacked parent c $$ Hfinish
  · iframe

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
