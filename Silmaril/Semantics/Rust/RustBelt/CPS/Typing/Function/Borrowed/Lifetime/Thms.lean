module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Borrowed.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Fracture.Thms
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Function.BorrowedLifetime

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Lifetime

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

/-- Frozen `frac_bor_lft_incl` (`frac_borrow.v:137–148`). A fractional
borrow of a lifetime token provides the live loan and reverse death transport. -/
theorem frac_bor_lft_incl (κ κ' : Lft) (q : Qp) :
    ⊢ lftCtx -∗ fracturedBorrow κ
      (fun r => lft_tok G.atomicName ⟨q.val * r.val, Rat.mul_pos q.2 r.2⟩ κ') -∗
      lft_incl G.atomicName κ κ' :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.frac_bor_lft_incl κ κ' q

/-- The borrowed-list loan of `lft_contexts.v:201–219`, with independent
fractions for the intersection token and the retained local context as
permitted by `type_call_iris'`. The close returns the exact original fraction. -/
theorem call_lifetime_loan (E : ExternalCtx) (L : LocalCtx) (κs : List Lft)
    (alive : ∀ κ ∈ κs, LocalLifetimeAlive (GF := GF) E L κ) (qL : Qp) (F : CoPset)
    (hF : ↑lftN ⊆ F) :
    ⊢ externalCtx E -∗ localCtxAt qL L ={F}=∗
      ∃ q : Qp, lft_tok G.atomicName q (κs.foldr lft_intersect static) ∗ localCtxAt qL.half L ∗
        (lft_tok G.atomicName q (κs.foldr lft_intersect static) -∗ localCtxAt qL.half L ={F}=∗
          localCtxAt qL L) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.call_lifetime_loan E L κs alive qL F hF

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
