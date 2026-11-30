module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Lifetime

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

/-- Frozen [`Endlft`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/lang.v#L645-656)
is `Skip`, one β-step from a poison argument to poison. -/
def endLifetimeExpr : Expr := .letIn .anon (.lit .poison) (.lit .poison)

/-- Frozen [`UnblockTctx`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/type_context.v#L291-292).
Given a death witness at the ended lifetime, transform the context under the full mask. -/
class UnblockTctx (κ : Lft) (T U : TypeCtx GF) : Prop where
  unblock_tctx : ∀ tid : NaInvPoolName, ⊢ lft_dead G.atomicName κ -∗ typeCtx tid T ={⊤}=∗ typeCtx tid U

/-- Recover every entry blocked at the exact lifetime, in context order.
The canonical keys decide equality of lifetime multisets. -/
def unblockEntries (κ : Lft) : TypeCtx GF → TypeCtx GF
  | [] => []
  | .hasty p own :: T => .hasty p own :: unblockEntries κ T
  | .blocked p κ' own :: T =>
      (if intersectionKey κ' = intersectionKey κ then .hasty p own else .blocked p κ' own) ::
        unblockEntries κ T

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
