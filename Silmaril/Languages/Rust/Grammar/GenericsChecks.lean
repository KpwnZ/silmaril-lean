module

meta import Lean.Elab.Tactic.Cbv
import all Silmaril.Languages.Rust.Grammar.Generics
import all Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.SimplePath
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex

/-! # Kernel-checked Rust generics fixtures over grouped source -/

namespace Silmaril.Languages.Rust.Grammar

-- The grouper drops the apostrophe using a string slice. This equation lets
-- kernel reduction compute the resulting names on the literal fixtures.
@[local cbv_eval] private theorem lifetimeSpelling (text : String) :
    (text.drop 1).toString = String.ofList (text.toList.drop 1) := by
  apply String.toList_inj.mp
  simp [String.Slice.toString_eq, String.toList_copy_drop]

private def fromSource {α : Type}
    (parse : Nat → List TokenTree → Except Diagnostic α) (source : String) :
    Except Diagnostic α := do
  let stream ← (lex source).bind group
  parse stream.eofByte stream.trees

private def params := fromSource parseGenericParamsPrefix

private def clause := fromSource parseWhereClausePrefix

private def wordAt (start stop : Nat) (text : String) : TokenTree :=
  .leaf ⟨start, stop⟩ (.word text)

private def punctAt (start : Nat) (ch : Char) (spacing : Spacing := .alone) : TokenTree :=
  .leaf ⟨start, start + 1⟩ (.punct ch spacing)

private def tyAt (start stop : Nat) (text : String) : Ty :=
  .path ⟨start, stop⟩ ⟨⟨start, stop⟩, text, false⟩ []

private def segmentAt (start stop : Nat) (text : String) : PathSegment Ty PathName :=
  ⟨.ident ⟨⟨start, stop⟩, text, false⟩, none⟩

-- UTF-8 trivia, raw names, trailing separators, an empty bounds clause, and
-- the explicit Box<> spelling represented by the shared Ty as Box with no args.
example : params "/*é*/<'r#gen:'a+'static+,r#type:,const r#where:Box<>,>where {}" =
    .ok (some ⟨⟨6, 55⟩, ⟨6, 7⟩,
      [⟨.lifetime ⟨7, 25⟩ ⟨⟨7, 13⟩, "r#gen"⟩ (some ⟨⟨13, 25⟩, ⟨13, 14⟩,
          [⟨⟨⟨14, 16⟩, "a"⟩, some ⟨16, 17⟩⟩, ⟨⟨⟨17, 24⟩, "static"⟩, some ⟨24, 25⟩⟩]⟩),
        some ⟨25, 26⟩⟩,
       ⟨.type ⟨26, 33⟩ ⟨⟨26, 32⟩, "type", true⟩ (some ⟨⟨32, 33⟩, ⟨32, 33⟩, []⟩),
        some ⟨33, 34⟩⟩,
       ⟨.const ⟨34, 53⟩ ⟨34, 39⟩ ⟨⟨40, 47⟩, "where", true⟩ ⟨47, 48⟩
          ⟨.path ⟨48, 53⟩ ⟨⟨48, 51⟩, "Box", false⟩ [],
            [wordAt 48 51 "Box", punctAt 51 '<' .joint, punctAt 52 '>' .joint]⟩,
        some ⟨53, 54⟩⟩], ⟨54, 55⟩⟩,
      [wordAt 55 60 "where", .group .brace ⟨61, 62⟩ ⟨62, 63⟩ []]) := by cbv

-- The third adjacent '>' closes the parameter list. The fourth and its
-- original joint spacing belong to the caller.
example : params "<T:?Tr<U<V,>>>>:tail" =
    .ok (some ⟨⟨0, 14⟩, ⟨0, 1⟩,
      [⟨.type ⟨1, 13⟩ ⟨⟨1, 2⟩, "T", false⟩ (some ⟨⟨2, 13⟩, ⟨2, 3⟩,
        [⟨.trait ⟨⟨3, 13⟩, none, some ⟨3, 4⟩,
          ⟨⟨⟨4, 13⟩, none, ⟨.ident ⟨⟨4, 6⟩, "Tr", false⟩,
            some ⟨none, ⟨6, 7⟩, [.path ⟨7, 12⟩ ⟨⟨7, 8⟩, "U", false⟩ [tyAt 9 10 "V"]],
              [], ⟨12, 13⟩⟩⟩, []⟩,
            [wordAt 4 6 "Tr", punctAt 6 '<', wordAt 7 8 "U", punctAt 8 '<', wordAt 9 10 "V",
              punctAt 10 ',' .joint, punctAt 11 '>' .joint, punctAt 12 '>' .joint]⟩⟩, none⟩]⟩),
        none⟩], ⟨13, 14⟩⟩,
      [punctAt 14 '>' .joint, punctAt 15 ':', wordAt 16 20 "tail"]) := by cbv

example : clause "/*é*/where <T as Tr>::A:(?::Tr<U,>)+'r#gen+, 'a:'_+, {x};" =
    .ok (some ⟨⟨6, 53⟩, ⟨6, 11⟩,
      [⟨.type ⟨12, 44⟩
          ⟨.qualifiedPath ⟨⟨12, 24⟩, ⟨12, 13⟩, tyAt 13 14 "T",
              some (⟨15, 17⟩, ⟨⟨18, 20⟩, none, segmentAt 18 20 "Tr", []⟩),
              ⟨20, 21⟩, ⟨⟨21, 23⟩, segmentAt 23 24 "A"⟩, []⟩,
            [punctAt 12 '<', wordAt 13 14 "T", wordAt 15 17 "as", wordAt 18 20 "Tr",
              punctAt 20 '>' .joint, punctAt 21 ':' .joint, punctAt 22 ':', wordAt 23 24 "A"]⟩
          ⟨⟨24, 44⟩, ⟨24, 25⟩,
            [⟨.trait ⟨⟨25, 36⟩, some (⟨25, 26⟩, ⟨35, 36⟩), some ⟨26, 27⟩,
              ⟨⟨⟨27, 35⟩, some ⟨27, 29⟩,
                ⟨.ident ⟨⟨29, 31⟩, "Tr", false⟩,
                  some ⟨none, ⟨31, 32⟩, [tyAt 32 33 "U"], [⟨33, 34⟩], ⟨34, 35⟩⟩⟩, []⟩,
                [punctAt 27 ':' .joint, punctAt 28 ':', wordAt 29 31 "Tr",
                  punctAt 31 '<', wordAt 32 33 "U", punctAt 33 ',' .joint, punctAt 34 '>']⟩⟩,
              some ⟨36, 37⟩⟩,
             ⟨.lifetime ⟨⟨37, 43⟩, "r#gen"⟩, some ⟨43, 44⟩⟩]⟩, some ⟨44, 45⟩⟩,
       ⟨.lifetime ⟨46, 52⟩ ⟨⟨46, 48⟩, "a"⟩
          ⟨⟨48, 52⟩, ⟨48, 49⟩, [⟨⟨⟨49, 51⟩, "_"⟩, some ⟨51, 52⟩⟩]⟩,
        some ⟨52, 53⟩⟩]⟩,
      [.group .brace ⟨54, 55⟩ ⟨56, 57⟩ [wordAt 55 56 "x"], punctAt 57 ';']) := by cbv

example : params "<>" = .ok (some ⟨⟨0, 2⟩, ⟨0, 1⟩, [], ⟨1, 2⟩⟩, []) := by cbv
example : params "where;" = .ok (none, [wordAt 0 5 "where", punctAt 5 ';']) := by cbv
example : clause "where{}" =
    .ok (some ⟨⟨0, 5⟩, ⟨0, 5⟩, []⟩, [.group .brace ⟨5, 6⟩ ⟨6, 7⟩ []]) := by cbv
example : clause "r#where;" = .ok (none, [wordAt 0 7 "r#where", punctAt 7 ';']) := by cbv

example : clause "where T:, <T>::A:;" =
    .ok (some ⟨⟨0, 17⟩, ⟨0, 5⟩,
      [⟨.type ⟨6, 8⟩ ⟨tyAt 6 7 "T", [wordAt 6 7 "T"]⟩ ⟨⟨7, 8⟩, ⟨7, 8⟩, []⟩,
        some ⟨8, 9⟩⟩,
       ⟨.type ⟨10, 17⟩
          ⟨.qualifiedPath ⟨⟨10, 16⟩, ⟨10, 11⟩, tyAt 11 12 "T", none, ⟨12, 13⟩,
              ⟨⟨13, 15⟩, segmentAt 15 16 "A"⟩, []⟩,
            [punctAt 10 '<', wordAt 11 12 "T", punctAt 12 '>' .joint, punctAt 13 ':' .joint,
              punctAt 14 ':', wordAt 15 16 "A"]⟩
          ⟨⟨16, 17⟩, ⟨16, 17⟩, []⟩, none⟩]⟩, [punctAt 17 ';']) := by cbv

private def semicolon : TokenTree → Bool
  | .leaf _ (.punct ';' _) => true
  | _ => false

example : fromSource (fun eof => parseLifetimeBoundsPrefix eof semicolon) ": 'a + ;rest" =
    .ok (⟨⟨0, 6⟩, ⟨0, 1⟩, [⟨⟨⟨2, 4⟩, "a"⟩, some ⟨5, 6⟩⟩]⟩,
      [punctAt 7 ';', wordAt 8 12 "rest"]) := by cbv

private def paramKinds (parsed : Option GenericParams × List TokenTree) : List String :=
  parsed.1.toList.flatMap fun p => p.params.map fun entry =>
    match entry.value with
    | .type _ name _ => name.text
    | .lifetime _ name _ => "'" ++ name.text
    | .const _ _ name _ _ => "const " ++ name.text

-- Parsing preserves the written order and duplicate names for later validation.
example : (params "<T, 'a, const T: (U,), T>").map paramKinds =
    .ok ["T", "'a", "const T", "T"] := by cbv
example : (params "<'static, '_>").map paramKinds = .ok ["'static", "'_"] := by cbv

private def issue {α : Type} : Except Diagnostic α → Option (Phase × ErrorCode × Span)
  | .ok _ => none
  | .error d => some (d.phase, d.code, d.span)

example : issue (params "<  ") = some (.parse, .expected, ⟨3, 3⟩) := by cbv
example : issue (params "<,>") = some (.parse, .expected, ⟨1, 2⟩) := by cbv
example : issue (params "<T,,U>") = some (.parse, .expected, ⟨3, 4⟩) := by cbv
example : issue (params "<T U>") = some (.parse, .expected, ⟨3, 4⟩) := by cbv
example : issue (params "<const N T>") = some (.parse, .expected, ⟨9, 10⟩) := by cbv
example : issue (params "<const N::T>") = some (.parse, .expected, ⟨8, 9⟩) := by cbv
example : issue (params "<const N:>") = some (.parse, .expected, ⟨9, 10⟩) := by cbv
example : issue (params "<'fn>") = some (.parse, .expected, ⟨2, 4⟩) := by cbv
example : issue (params "<'a: Tr>") = some (.parse, .expected, ⟨5, 7⟩) := by cbv
example : issue (params "<T: +>") = some (.parse, .expected, ⟨4, 5⟩) := by cbv
example : issue (params "<T: Tr++>") = some (.parse, .expected, ⟨7, 8⟩) := by cbv
example : issue (params "<T: ?'a>") = some (.parse, .expected, ⟨5, 6⟩) := by cbv
example : issue (params "<T: ?(Tr)>") = some (.parse, .expected, ⟨5, 9⟩) := by cbv
example : issue (params "<T: ('a)>") = some (.parse, .expected, ⟨5, 6⟩) := by cbv
example : issue (params "<T: (Tr + U)>") = some (.parse, .expected, ⟨8, 9⟩) := by cbv
example : issue (params "<T: (Tr::)>") = some (.parse, .expected, ⟨9, 9⟩) := by cbv
example : issue (params "<T: <U>::Tr>") = some (.parse, .expected, ⟨4, 5⟩) := by cbv

example : issue (params "<T=U>") = some (.parse, .expected, ⟨2, 3⟩) := by cbv
example : issue (params "<const N: u8=1>") = some (.parse, .expected, ⟨12, 13⟩) := by cbv
example : issue (params "<T: for<'a> Tr>") = some (.parse, .expected, ⟨4, 7⟩) := by cbv
example : issue (params "<T: use<T>>") = some (.parse, .expected, ⟨4, 7⟩) := by cbv
example : issue (params "<T: Tr<A=U>>") = some (.parse, .expected, ⟨8, 9⟩) := by cbv
example : issue (params "<T: Tr<A:U>>") = some (.parse, .expected, ⟨8, 9⟩) := by cbv
example : issue (params "<T: Tr<1>>") = some (.parse, .unsupported, ⟨7, 8⟩) := by cbv
example : issue (params "<T: Tr<'a>>") = some (.parse, .unsupported, ⟨7, 8⟩) := by cbv
example : issue (params "<T: Tr(U)>") = some (.parse, .unsupported, ⟨6, 9⟩) := by cbv

example : issue (clause "where , {}") = some (.parse, .expected, ⟨6, 7⟩) := by cbv
example : issue (clause "where T {}") = some (.parse, .expected, ⟨8, 10⟩) := by cbv
example : issue (clause "where T: Tr U: Tr {}") = some (.parse, .expected, ⟨12, 13⟩) := by cbv
example : issue (clause "where 'a: 'b + Tr {}") = some (.parse, .expected, ⟨15, 17⟩) := by cbv
example : issue (clause "where T = U {}") = some (.parse, .expected, ⟨8, 9⟩) := by cbv
example : issue (clause "where T: Tr = U {}") = some (.parse, .expected, ⟨12, 13⟩) := by cbv
example : issue (clause "where <T>::A: Tr {}") = some (.parse, .unsupported, ⟨6, 9⟩) := by cbv

end Silmaril.Languages.Rust.Grammar
