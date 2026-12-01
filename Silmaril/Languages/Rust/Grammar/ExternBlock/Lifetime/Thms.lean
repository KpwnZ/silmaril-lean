module

public import Silmaril.Languages.Rust.Grammar.ExternBlock.Lifetime.Parser
public import Silmaril.Languages.Rust.Grammar.ItemSequence
import Silmaril.Proofs.Languages.Rust.Grammar.ExternBlock.Lifetime

public section

namespace Silmaril.Languages.Rust.Grammar

/-- The angle clause's exact result and suffix, delegating only the outer
attribute prefix of each binder to the shared parser. -/
theorem parseForeignLifetimeParamsPrefix_iff {eofByte : Nat} {trees rest : List TokenTree}
    {params : Option ForeignLifetimeParams} :
    parseForeignLifetimeParamsPrefix eofByte trees = .ok (params, rest) ↔
      ForeignLifetimeParamsPrefix (fun eof trees attrs suffix =>
        ItemSequence.parseOuterAttrs eof trees = .ok (attrs, suffix)) eofByte trees params rest :=
  Proofs.Languages.Rust.Grammar.parseForeignLifetimeParamsPrefix_iff

/-- The shared ranked/unranked body records the exact delegated type and
trait identifier around the written colon, leaving the untouched suffix. -/
theorem parseForeignTypePredicatePrefix_iff {eofByte : Nat} {trees rest : List TokenTree}
    {ty : List TokenTree → Except Diagnostic (Ty × List TokenTree)}
    {ident : List TokenTree → Except Diagnostic (Ident × List TokenTree)}
    {predicate : ForeignTypePredicate} :
    parseForeignTypePredicatePrefix eofByte ty ident trees = .ok (predicate, rest) ↔
      ForeignTypePredicatePrefix (fun input value suffix => ty input = .ok (value, suffix))
        (fun input value suffix => ident input = .ok (value, suffix)) trees predicate rest :=
  Proofs.Languages.Rust.Grammar.parseForeignTypePredicatePrefix_iff

/-- Exact predicate order, spans and suffix, leaving the semicolon for the
function declaration. Only type subjects and trait names are delegated. -/
theorem parseForeignWherePrefix_iff {eofByte : Nat} {trees rest : List TokenTree}
    {ty : List TokenTree → Except Diagnostic (Ty × List TokenTree)}
    {ident : List TokenTree → Except Diagnostic (Ident × List TokenTree)}
    {predicates : Option ForeignLifetimeWhere} :
    parseForeignWherePrefix eofByte ty ident trees = .ok (predicates, rest) ↔
      ForeignWherePrefix (fun input value suffix => ty input = .ok (value, suffix))
        (fun input value suffix => ident input = .ok (value, suffix)) trees predicates rest :=
  Proofs.Languages.Rust.Grammar.parseForeignWherePrefix_iff

end Silmaril.Languages.Rust.Grammar
