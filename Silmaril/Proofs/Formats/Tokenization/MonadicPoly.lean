module

public import Silmaril.Formats.Tokenization.MonadicPoly

public section

namespace Silmaril.Proofs.Formats.Tokenization

open Silmaril.Formats.Tokenization

universe u

namespace PrefixParser

/-- `tokenList` on the empty list is `pure ([], input)`. -/
theorem tokenList_nil {m : Type u → Type u} [Monad m]
    {Token : Type u} (step : Token → PrefixParser m Token)
    (input : List UInt8) :
    PrefixParser.tokenList step ([] : List Token) input = pure ([], input) := rfl

/-- `tokenList` on `t :: ts` unfolds as the do-notation definition. -/
theorem tokenList_cons {m : Type u → Type u} [Monad m]
    {Token : Type u} (step : Token → PrefixParser m Token)
    (t : Token) (ts : List Token) (input : List UInt8) :
    PrefixParser.tokenList step (t :: ts) input =
      (step t input >>= fun (matched, rest) =>
        PrefixParser.tokenList step ts rest >>= fun (tail, rest') =>
          pure (matched :: tail, rest')) := rfl

-- ─── Helper: x >>= pure = x ──────────────────────────────────────────────────

private theorem bind_pure_self {m : Type u → Type u} [Monad m] [LawfulMonad m]
    {α : Type u} (x : m α) : x >>= pure = x := by
  -- x >>= fun a => pure (id a) = id <$> x (by bind_pure_comp)
  -- id <$> x = x (by id_map)
  have h : x >>= (fun a => pure (id a)) = x := by
    rw [LawfulMonad.bind_pure_comp]
    exact LawfulFunctor.id_map x
  exact h

/-- Running two token lists in sequence equals running their concatenation.
This is the **append / composition** law for `PrefixParser.tokenList`. -/
theorem tokenList_append {m : Type u → Type u} [Monad m] [LawfulMonad m]
    {Token : Type u} (step : Token → PrefixParser m Token)
    (ts₁ ts₂ : List Token) (input : List UInt8) :
    PrefixParser.tokenList step (ts₁ ++ ts₂) input =
      (PrefixParser.tokenList step ts₁ input >>= fun (r₁, mid) =>
        PrefixParser.tokenList step ts₂ mid >>= fun (r₂, rest) =>
          pure (r₁ ++ r₂, rest)) := by
  induction ts₁ generalizing input with
  | nil =>
    simp only [List.nil_append, PrefixParser.tokenList, LawfulMonad.pure_bind, List.nil_append]
    -- Goal: tokenList step ts₂ input = tokenList step ts₂ input >>= fun p => pure (p.fst, p.snd)
    have heta : (fun (p : List Token × List UInt8) => (pure : _ → m _) (p.fst, p.snd)) = pure :=
      funext fun p => congrArg pure (Prod.eta p)
    rw [heta]
    exact (bind_pure_self _).symm
  | cons t ts ih =>
    simp only [List.cons_append, PrefixParser.tokenList]
    rw [LawfulMonad.bind_assoc]
    congr 1
    funext ⟨matched, rest⟩
    rw [ih rest]
    simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind, List.cons_append]

end PrefixParser

end Silmaril.Proofs.Formats.Tokenization
