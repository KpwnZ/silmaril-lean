module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Continuation.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms
import Iris.ProofMode.Tactics.Loeb

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing
open Iris Iris.BI Iris.Std Iris.ProgramLogic

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private theorem continuation_substitution {n : Nat} (name : Binder) (params : Vector Binder n)
    (body : Expr) (k : Value) (args : Vector Value n) :
    body.substValues (name :: params.toList) (k :: args.toList) =
      some (continuationBody name params body k args) := by
  unfold continuationBody
  have present : (body.substValues (name :: params.toList) (k :: args.toList)).isSome = true := by
    unfold Expr.substValues
    apply (substList_isSome ..).2
    simp
  cases h : body.substValues (name :: params.toList) (k :: args.toList) <;> simp_all

theorem type_cont {n : Nat} (E : ExternalCtx) (entryL bodyL : LocalCtx) (C : ContCtx GF)
    (T : TypeCtx GF) (inputs : Vector Value n → TypeCtx GF) (name : Binder)
    (params : Vector Binder n) (cont body : Expr)
    (closedCont : cont.Closed (Binder.names (name :: params.toList)))
    (closedBody : body.Closed (Binder.names [name])) :
    (∀ k : Value, typedBody E bodyL (⟨k, entryL, n, inputs⟩ :: C) T
      (Expr.substBinder name k.toExpr body)) ⊢
    (□ ∀ (k : Value) (args : Vector Value n), typedBody E entryL
      (⟨k, entryL, n, inputs⟩ :: C) (inputs args) (continuationBody name params cont k args)) -∗
    typedBody E bodyL C T (Expr.letCont name params.toList cont body) := by
  let k := Value.recursive name params.toList cont closedCont
  have letStep : Expr.letCont name params.toList cont body =
      Expr.app (Value.recursive .anon [name] body closedBody).toExpr [k.toExpr] := rfl
  have result : unaryBody .anon name body k = Expr.substBinder name k.toExpr body := rfl
  iunfold typedBody
  iintro Hbody #Hcont %tid #HLft #HE Hpool HL HC HT
  isimp only [letStep]
  iapply wp_rec_one .anon name body closedBody k
  inext
  isimp only [result]
  iapply Hbody $$ %k %tid HLft HE Hpool HL [HC] HT
  iloeb as IH
  iunfold contCtx
  iintro %x %mem
  rcases List.mem_cons.mp mem with rfl | mem
  · iunfold contCtxEntry
    iintro %args Hpool HL HT
    have subst := continuation_substitution name params cont k args
    iapply wp_rec_values name params.toList cont closedCont args.toList subst
    inext
    iapply Hcont $$ %k %args %tid HLft HE Hpool HL (IH $$ HC) HT
  · iunfold contCtx at HC
    iapply HC $$ %x %mem

theorem type_cont_norec {n : Nat} (E : ExternalCtx) (entryL bodyL : LocalCtx) (C : ContCtx GF)
    (T : TypeCtx GF) (inputs : Vector Value n → TypeCtx GF) (name : Binder)
    (params : Vector Binder n) (cont body : Expr)
    (closedCont : cont.Closed (Binder.names (name :: params.toList)))
    (closedBody : body.Closed (Binder.names [name])) :
    (∀ k : Value, typedBody E bodyL (⟨k, entryL, n, inputs⟩ :: C) T
      (Expr.substBinder name k.toExpr body)) ⊢
    (∀ (k : Value) (args : Vector Value n), typedBody E entryL C
      (inputs args) (continuationBody name params cont k args)) -∗
    typedBody E bodyL C T (Expr.letCont name params.toList cont body) := by
  let k := Value.recursive name params.toList cont closedCont
  have letStep : Expr.letCont name params.toList cont body =
      Expr.app (Value.recursive .anon [name] body closedBody).toExpr [k.toExpr] := rfl
  have result : unaryBody .anon name body k = Expr.substBinder name k.toExpr body := rfl
  iunfold typedBody
  iintro Hbody Hcont %tid #HLft #HE Hpool HL HC HT
  isimp only [letStep]
  iapply wp_rec_one .anon name body closedBody k
  inext
  isimp only [result]
  iapply Hbody $$ %k %tid HLft HE Hpool HL [HC Hcont] HT
  iunfold contCtx
  iintro %entry %mem
  rcases List.mem_cons.mp mem with rfl | mem
  · iunfold contCtxEntry
    iintro %args Hpool HL HT
    have subst := continuation_substitution name params cont k args
    iapply wp_rec_values name params.toList cont closedCont args.toList subst
    inext
    iapply Hcont $$ %k %args %tid HLft HE Hpool HL HC HT
  · iunfold contCtx at HC
    iapply HC $$ %entry %mem

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
