module

public import Silmaril.Machine.Lemon.Grammar.Defs
import Silmaril.Proofs.Machine.Lemon.Grammar.Transport

namespace Silmaril.Machine.Lemon.Compilation.Grammar

/-- The same ordered lifecycle derivation is valid after replacing the ordered
provider receipts by receipts that preserve the observations it uses. -/
public theorem Outcome.transport {C A K S R T V W O D I N : Type}
    {spec : Spec C A K S R T V W O D} {src : CallModel I} {dst : CallModel N}
    {resources before req result calls events after actual} {rel : I → N → Prop}
    (transfer : ∀ {i n}, rel i n → src.Refines dst i n)
    (h : Outcome spec src resources before req result calls events after)
    (related : List.Forall₂ rel calls actual) :
    Outcome spec dst resources before req result actual events after :=
  Proofs.outcome transfer h related

/-- A push starting inline and making no allocator calls has the same events
and result in the fixed-capacity abstract runtime, even with growth configured. -/
public theorem Feed.toFixedInline {C A K S R T V W O D Call : Type}
    {spec : Spec C A K S R T V W O D} {model : CallModel Call} {resources}
    {context extra input stack block world stack' block' world' events calls}
    (h : Feed spec model resources context extra input stack block world stack' block' world' events calls)
    (inline : block = .inline) (quiet : calls = []) :
    block' = .inline ∧ Silmaril.Formats.Lemon.Runtime.Feed spec.machine spec.handler spec.layout.capacity
      context extra input stack world stack' world' events :=
  Proofs.feedInline h inline quiet

end Silmaril.Machine.Lemon.Compilation.Grammar
