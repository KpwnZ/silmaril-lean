module

meta import Lean.Elab.Tactic.Cbv
import all Init.Data.Array.BinSearch
import all Silmaril.Languages.Rust.Frontend.Items
import all Silmaril.Languages.Rust.Grammar.Attribute
import all Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.Generics
import all Silmaril.Languages.Rust.Grammar.Items
import all Silmaril.Languages.Rust.Grammar.ItemSequence
import all Silmaril.Languages.Rust.Grammar.MacroInvocation
import all Silmaril.Languages.Rust.Grammar.MacroRules
import Silmaril.Languages.Rust.Grammar.MacroRules.Thms
import all Silmaril.Languages.Rust.Grammar.ModuleBody.Defs
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.SimplePath
import all Silmaril.Languages.Rust.Grammar.Visibility.Defs
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex
import all Silmaril.Languages.Rust.Token.UnicodeXid

namespace Silmaril.Languages.Rust.Frontend.MacroRulesChecks

open Grammar (MacroRuleForest MacroRulesGrammar ParsedMacroRuleContents parseMacroRulesDefinition
  parseMacroRulesDefinition_sound parseMacroRulesDefinition_complete parseMacroRepetitionTail_iff
  parseMacroRuleContents_iff parseMacroRulesDefinition_iff parseMacroRepetitionTail)

#print axioms parseMacroRulesDefinition_sound
#print axioms parseMacroRulesDefinition_complete
#print axioms parseMacroRepetitionTail_iff
#print axioms parseMacroRuleContents_iff
#print axioms parseMacroRulesDefinition_iff

@[local cbv_eval] private theorem lifetimeSpelling (text : String) :
    (text.drop 1).toString = String.ofList (text.toList.drop 1) := by
  apply String.toList_inj.mp
  simp [String.Slice.toString_eq, String.toList_copy_drop]

private def nestedSource : String :=
  "mod outer { #[a] macro_rules! r#m [([$($( $r#é:ident ),+);*] $($gen:expr_2021)?;$_:tt) => " ++
  "{ [$([$($r#é),+]);*] $($gen)? $_ b'x' :: }; {} => [fn];]; struct Tail; } struct After;"

private def punct (start : Nat) (c : Char) (spacing : Spacing := .alone) : MacroRuleTree :=
  .token ⟨⟨start, start + 1⟩, .punct c spacing⟩

private def firstRule : MacroRule :=
  ⟨⟨.paren, ⟨35, 36⟩, ⟨86, 87⟩,
     [.group .bracket ⟨36, 37⟩ ⟨60, 61⟩
        [.repetition ⟨37, 38⟩ ⟨38, 39⟩ ⟨57, 58⟩
           [.repetition ⟨39, 40⟩ ⟨40, 41⟩ ⟨54, 55⟩
              [.binding ⟨42, 43⟩ ⟨43, 47⟩ "r#é" ⟨47, 48⟩ ⟨48, 53⟩ "ident"]
              (some (.leaf ⟨⟨55, 56⟩, .punct ',' .joint⟩)) .oneOrMore ⟨56, 57⟩]
           (some (.leaf ⟨⟨58, 59⟩, .punct ';' .joint⟩)) .zeroOrMore ⟨59, 60⟩],
      .repetition ⟨62, 63⟩ ⟨63, 64⟩ ⟨78, 79⟩
        [.binding ⟨64, 65⟩ ⟨65, 68⟩ "gen" ⟨68, 69⟩ ⟨69, 78⟩ "expr_2021"]
        none .zeroOrOne ⟨79, 80⟩,
      punct 80 ';' .joint,
      .binding ⟨81, 82⟩ ⟨82, 83⟩ "_" ⟨83, 84⟩ ⟨84, 86⟩ "tt"]⟩,
    ⟨88, 89⟩, ⟨89, 90⟩,
    ⟨.brace, ⟨91, 92⟩, ⟨133, 134⟩,
     [.group .bracket ⟨93, 94⟩ ⟨111, 112⟩
        [.repetition ⟨94, 95⟩ ⟨95, 96⟩ ⟨108, 109⟩
           [.group .bracket ⟨96, 97⟩ ⟨107, 108⟩
              [.repetition ⟨97, 98⟩ ⟨98, 99⟩ ⟨104, 105⟩
                 [.reference ⟨99, 100⟩ ⟨100, 104⟩ "r#é"]
                 (some (.leaf ⟨⟨105, 106⟩, .punct ',' .joint⟩)) .oneOrMore ⟨106, 107⟩]]
           (some (.leaf ⟨⟨109, 110⟩, .punct ';' .joint⟩)) .zeroOrMore ⟨110, 111⟩],
      .repetition ⟨113, 114⟩ ⟨114, 115⟩ ⟨119, 120⟩
        [.reference ⟨115, 116⟩ ⟨116, 119⟩ "gen"] none .zeroOrOne ⟨120, 121⟩,
      .reference ⟨122, 123⟩ ⟨123, 124⟩ "_",
      .token ⟨⟨125, 129⟩, .literal .byteChar "b'x'"⟩, punct 130 ':' .joint, punct 131 ':']⟩⟩

private def secondRule : MacroRule :=
  ⟨⟨.brace, ⟨136, 137⟩, ⟨137, 138⟩, []⟩, ⟨139, 140⟩, ⟨140, 141⟩,
    ⟨.bracket, ⟨142, 143⟩, ⟨145, 146⟩, [.token ⟨⟨143, 145⟩, .word "fn"⟩]⟩⟩

set_option maxRecDepth 4096 in
example :
    (match parseItemFile nestedSource with
    | .ok ⟨_, [], [⟨_, .modItem ⟨_, _, _, .inline _ _ []
        [⟨⟨[_], none⟩, .macroRulesItem item⟩, ⟨_, .structItem tail⟩]⟩⟩, ⟨_, .structItem after⟩]⟩ =>
      (parseMacroRulesDefinition item).toOption.map fun defn =>
        (defn.item.span, defn.item.keywordSpan, defn.item.bangSpan, defn.item.name,
         defn.item.payload.delimiter, defn.item.payload.openSpan, defn.item.payload.closeSpan,
         defn.item.semiSpan, defn.first, defn.rest, defn.trailingSemiSpan, tail.name.text, after.name.text)
    | _ => none) =
    some (⟨17, 149⟩, ⟨17, 28⟩, ⟨28, 29⟩, ⟨⟨30, 33⟩, "m", true⟩,
      .bracket, ⟨34, 35⟩, ⟨147, 148⟩, some ⟨148, 149⟩, firstRule,
      [(⟨134, 135⟩, secondRule)], some ⟨146, 147⟩, "Tail", "After") := by cbv

private def opaqueDefinition (source : String) : Option MacroRulesItem :=
  match parseItemFile source with
  | .ok ⟨_, _, [⟨_, .macroRulesItem item⟩]⟩ => some item
  | _ => none

private def checked (source : String) : Option (Except Diagnostic MacroRulesDefinition) :=
  (opaqueDefinition source).map parseMacroRulesDefinition

private def envelopeItem : MacroRulesItem :=
  ⟨⟨0, 32⟩, ⟨0, 11⟩, ⟨11, 12⟩, ⟨⟨13, 14⟩, "m", false⟩,
    ⟨.bracket, ⟨15, 16⟩, ⟨30, 31⟩,
      [.group .paren ⟨16, 17⟩ ⟨17, 18⟩ [],
       .leaf ⟨18, 19⟩ (.punct '=' .joint), .leaf ⟨19, 20⟩ (.punct '>' .alone),
       .group .brace ⟨20, 21⟩ ⟨21, 22⟩ [], .leaf ⟨22, 23⟩ (.punct ';' .alone),
       .group .bracket ⟨23, 24⟩ ⟨24, 25⟩ [],
       .leaf ⟨25, 26⟩ (.punct '=' .joint), .leaf ⟨26, 27⟩ (.punct '>' .alone),
       .group .paren ⟨27, 28⟩ ⟨28, 29⟩ [], .leaf ⟨29, 30⟩ (.punct ';' .alone)]⟩,
    some ⟨31, 32⟩⟩

private def envelopeResult : MacroRulesDefinition :=
  ⟨envelopeItem,
    ⟨⟨.paren, ⟨16, 17⟩, ⟨17, 18⟩, []⟩, ⟨18, 19⟩, ⟨19, 20⟩,
     ⟨.brace, ⟨20, 21⟩, ⟨21, 22⟩, []⟩⟩,
    [(⟨22, 23⟩, ⟨⟨.bracket, ⟨23, 24⟩, ⟨24, 25⟩, []⟩, ⟨25, 26⟩, ⟨26, 27⟩,
                 ⟨.paren, ⟨27, 28⟩, ⟨28, 29⟩, []⟩⟩)],
    some ⟨29, 30⟩⟩

example : checked "macro_rules! m [()=>{};[]=>();];" = some (.ok envelopeResult) := by
  have source : opaqueDefinition "macro_rules! m [()=>{};[]=>();];" = some envelopeItem := by cbv
  have derivation : MacroRulesGrammar ParsedMacroRuleContents envelopeItem envelopeResult :=
    .definition (.arm (by cbv) (by cbv)) (.next (.arm (by cbv) (by cbv)) .trailing)
  simp [checked, source, parseMacroRulesDefinition_complete derivation]

-- A strict keyword can be a metavariable name. Raw fragment spellings are
-- retained, and a colon after a transcriber reference is an ordinary leaf.
example :
    (match checked "macro_rules! m(($ /*c*/ fn : r#ident) => {$ fn:ident});" with
    | some (.ok defn) =>
      some (defn.item.payload.delimiter, defn.first.matcher.children,
        defn.first.transcriber.children, defn.rest, defn.trailingSemiSpan)
    | _ => none) =
    some (.paren, [.binding ⟨16, 17⟩ ⟨24, 26⟩ "fn" ⟨27, 28⟩ ⟨29, 36⟩ "r#ident"],
      [.reference ⟨42, 43⟩ ⟨44, 46⟩ "fn", punct 46 ':', .token ⟨⟨47, 52⟩, .word "ident"⟩],
      [], none) := by cbv

private def inBody (body : String) : String :=
  "macro_rules! m {" ++ body ++ "}"

private def deepSource : String :=
  inBody "([{ $($($gen:r#ident),+);* }]) => [({ $($([$gen]),+);* $()* })]"

private def deepArm : MacroRule :=
  ⟨⟨.paren, ⟨16, 17⟩, ⟨45, 46⟩,
    [.group .bracket ⟨17, 18⟩ ⟨44, 45⟩
      [.group .brace ⟨18, 19⟩ ⟨43, 44⟩
        [.repetition ⟨20, 21⟩ ⟨21, 22⟩ ⟨39, 40⟩
          [.repetition ⟨22, 23⟩ ⟨23, 24⟩ ⟨36, 37⟩
            [.binding ⟨24, 25⟩ ⟨25, 28⟩ "gen" ⟨28, 29⟩ ⟨29, 36⟩ "r#ident"]
            (some (.leaf ⟨⟨37, 38⟩, .punct ',' .joint⟩)) .oneOrMore ⟨38, 39⟩]
          (some (.leaf ⟨⟨40, 41⟩, .punct ';' .joint⟩)) .zeroOrMore ⟨41, 42⟩]]]⟩,
   ⟨47, 48⟩, ⟨48, 49⟩,
   ⟨.bracket, ⟨50, 51⟩, ⟨78, 79⟩,
    [.group .paren ⟨51, 52⟩ ⟨77, 78⟩
      [.group .brace ⟨52, 53⟩ ⟨76, 77⟩
        [.repetition ⟨54, 55⟩ ⟨55, 56⟩ ⟨67, 68⟩
          [.repetition ⟨56, 57⟩ ⟨57, 58⟩ ⟨64, 65⟩
            [.group .bracket ⟨58, 59⟩ ⟨63, 64⟩ [.reference ⟨59, 60⟩ ⟨60, 63⟩ "gen"]]
            (some (.leaf ⟨⟨65, 66⟩, .punct ',' .joint⟩)) .oneOrMore ⟨66, 67⟩]
          (some (.leaf ⟨⟨68, 69⟩, .punct ';' .joint⟩)) .zeroOrMore ⟨69, 70⟩,
         .repetition ⟨71, 72⟩ ⟨72, 73⟩ ⟨73, 74⟩ [] none .zeroOrMore ⟨74, 75⟩]]]⟩⟩

set_option maxRecDepth 4096 in
example :
    (match opaqueDefinition deepSource with
    | some item => MacroRulesGrammar MacroRuleForest item ⟨item, deepArm, [], none⟩
    | none => False) := by
  cbv
  apply parseMacroRulesDefinition_iff.mp
  cbv

-- A dangling transcriber dollar inside a group nested in a repetition has
-- no derivation, even though the item envelope is accepted.
example :
    (match opaqueDefinition (inBody "() => [({ $([$])+ })]") with
    | some item => ∀ result, ¬ MacroRulesGrammar MacroRuleForest item result
    | none => False) := by
  cbv
  intro result derives
  have parsed := parseMacroRulesDefinition_iff.mpr derives
  cbv at parsed
  cases parsed

private def deepIssue (body : String) : Option (Phase × ErrorCode × Span × Option Span × String) :=
  match checked (inBody body) with
  | some (.error d) => some (d.phase, d.code, d.span, d.relatedSpan, d.message)
  | _ => none

private def lifetimeSource : String :=
  inBody "([$( $gen:ident )'r#é /* gap */ + =]) => { ($($gen)'λ* 'static) }"

private def lifetimeArm : MacroRule :=
  ⟨⟨.paren, ⟨16, 17⟩, ⟨53, 54⟩,
    [.group .bracket ⟨17, 18⟩ ⟨52, 53⟩
      [.repetition ⟨18, 19⟩ ⟨19, 20⟩ ⟨32, 33⟩
        [.binding ⟨21, 22⟩ ⟨22, 25⟩ "gen" ⟨25, 26⟩ ⟨26, 31⟩ "ident"]
        (some (.lifetime ⟨33, 34⟩ ⟨34, 38⟩ "r#é")) .oneOrMore ⟨49, 50⟩,
       punct 51 '=']]⟩,
   ⟨55, 56⟩, ⟨56, 57⟩,
   ⟨.brace, ⟨58, 59⟩, ⟨82, 83⟩,
    [.group .paren ⟨60, 61⟩ ⟨80, 81⟩
      [.repetition ⟨61, 62⟩ ⟨62, 63⟩ ⟨67, 68⟩
        [.reference ⟨63, 64⟩ ⟨64, 67⟩ "gen"]
        (some (.lifetime ⟨68, 69⟩ ⟨69, 71⟩ "λ")) .zeroOrMore ⟨71, 72⟩,
       punct 73 '\'' .joint, .token ⟨⟨74, 80⟩, .word "static"⟩]]⟩⟩

set_option maxRecDepth 4096 in
example :
    (match opaqueDefinition lifetimeSource with
    | some item => MacroRulesGrammar MacroRuleForest item ⟨item, lifetimeArm, [], none⟩
    | none => False) := by
  cbv
  apply parseMacroRulesDefinition_iff.mp
  cbv

example :
    (match checked (inBody "($($x:ident)'a'+) => {}") with
    | some (.ok defn) => some defn.first.matcher.children
    | _ => none) =
    some [.repetition ⟨17, 18⟩ ⟨18, 19⟩ ⟨27, 28⟩
      [.binding ⟨19, 20⟩ ⟨20, 21⟩ "x" ⟨21, 22⟩ ⟨22, 27⟩ "ident"]
      (some (.leaf ⟨⟨28, 31⟩, .literal .char "'a'"⟩)) .oneOrMore ⟨31, 32⟩] := by cbv

example : deepIssue "($($x:ident)'a?) => {}" =
    some (.parse, .expected, ⟨28, 30⟩, some ⟨30, 31⟩, "`?` repetition takes no separator") := by cbv

example : deepIssue "($($x:ident)*) => {$($x)'a?}" =
    some (.parse, .expected, ⟨40, 42⟩, some ⟨42, 43⟩, "`?` repetition takes no separator") := by cbv

example : deepIssue "($($x:ident)'a) => {}" =
    some (.parse, .expected, ⟨30, 30⟩, none, "expected macro repetition operator `*`, `+`, or `?`") := by cbv

example : deepIssue "($($x:ident)'a+=) => {}" =
    some (.parse, .expected, ⟨30, 31⟩, none, "expected macro repetition operator `*`, `+`, or `?`") := by cbv

example : parseItemFile (inBody "($($x:ident)' a+) => {}") =
    .error ⟨.lex, .invalidLexeme, ⟨28, 40⟩, none, "unterminated single-quoted literal"⟩ := by cbv

-- Hand-built streams check both guards directly. Production grouping only
-- emits the apostrophe/name pair for a lexically contiguous lifetime.
example : (parseMacroRepetitionTail 3
    [.leaf ⟨0, 1⟩ (.punct '\'' .alone), .leaf ⟨1, 2⟩ (.word "a"), .leaf ⟨2, 3⟩ (.punct '+' .alone)]
    ).mapError (·.span) = .error ⟨1, 2⟩ := by cbv

example : (parseMacroRepetitionTail 4
    [.leaf ⟨0, 1⟩ (.punct '\'' .joint), .leaf ⟨2, 3⟩ (.word "a"), .leaf ⟨3, 4⟩ (.punct '+' .alone)]
    ).mapError (·.span) = .error ⟨2, 3⟩ := by cbv

-- The fragment follow-set restriction is independent of separator syntax.
example : ((checked (inBody "($($x:expr)'a*) => {}")).any Except.isOk) = true := by cbv

private def compoundSource : String :=
  inBody "([$($gen:ident)=>+ z] $($x:tt)+=*) => {($($gen)*=* q) $($x)=> +}"

private def compoundArm : MacroRule :=
  ⟨⟨.paren, ⟨16, 17⟩, ⟨49, 50⟩,
    [.group .bracket ⟨17, 18⟩ ⟨36, 37⟩
      [.repetition ⟨18, 19⟩ ⟨19, 20⟩ ⟨30, 31⟩
        [.binding ⟨20, 21⟩ ⟨21, 24⟩ "gen" ⟨24, 25⟩ ⟨25, 30⟩ "ident"]
        (some (.compound ⟨.fatArrow, ⟨31, 32⟩, ⟨32, 33⟩, .joint, none⟩)) .oneOrMore ⟨33, 34⟩,
       .token ⟨⟨35, 36⟩, .word "z"⟩],
     .repetition ⟨38, 39⟩ ⟨39, 40⟩ ⟨45, 46⟩
       [.binding ⟨40, 41⟩ ⟨41, 42⟩ "x" ⟨42, 43⟩ ⟨43, 45⟩ "tt"]
       (some (.compound ⟨.plusEq, ⟨46, 47⟩, ⟨47, 48⟩, .joint, none⟩)) .zeroOrMore ⟨48, 49⟩]⟩,
   ⟨51, 52⟩, ⟨52, 53⟩,
   ⟨.brace, ⟨54, 55⟩, ⟨79, 80⟩,
    [.group .paren ⟨55, 56⟩ ⟨68, 69⟩
      [.repetition ⟨56, 57⟩ ⟨57, 58⟩ ⟨62, 63⟩ [.reference ⟨58, 59⟩ ⟨59, 62⟩ "gen"]
        (some (.compound ⟨.starEq, ⟨63, 64⟩, ⟨64, 65⟩, .joint, none⟩)) .zeroOrMore ⟨65, 66⟩,
       .token ⟨⟨67, 68⟩, .word "q"⟩],
     .repetition ⟨70, 71⟩ ⟨71, 72⟩ ⟨74, 75⟩ [.reference ⟨72, 73⟩ ⟨73, 74⟩ "x"]
       (some (.compound ⟨.fatArrow, ⟨75, 76⟩, ⟨76, 77⟩, .alone, none⟩)) .oneOrMore ⟨78, 79⟩]⟩⟩

set_option maxRecDepth 4096 in
example :
    (match opaqueDefinition compoundSource with
    | some item => MacroRulesGrammar MacroRuleForest item ⟨item, compoundArm, [], none⟩
    | none => False) := by
  cbv
  apply parseMacroRulesDefinition_iff.mp
  cbv

example : deepIssue "($($x:ident)=>?) => {}" =
    some (.parse, .expected, ⟨28, 30⟩, some ⟨30, 31⟩, "`?` repetition takes no separator") := by cbv

example : deepIssue "($($x:ident)*) => {$($x)+=?}" =
    some (.parse, .expected, ⟨40, 42⟩, some ⟨42, 43⟩, "`?` repetition takes no separator") := by cbv

-- The space before '=' leaves '*' as the operator and two ordinary siblings.
example :
    (match checked (inBody "($($x:ident)* =+) => {}") with
    | some (.ok defn) => some defn.first.matcher.children
    | _ => none) =
    some [.repetition ⟨17, 18⟩ ⟨18, 19⟩ ⟨27, 28⟩
      [.binding ⟨19, 20⟩ ⟨20, 21⟩ "x" ⟨21, 22⟩ ⟨22, 27⟩ "ident"] none .zeroOrMore ⟨28, 29⟩,
      punct 30 '=' .joint, punct 31 '+'] := by cbv

example : ((checked (inBody "($($x:expr)*=*) => {}")).any Except.isOk) = true := by cbv

private def dotCompoundSource : String :=
  inBody "([$($x:ident)...+ z] $($y:tt)..=*) => {($($x)..=* q) $($y).. +}"

private def dotCompoundArm : MacroRule :=
  ⟨⟨.paren, ⟨16, 17⟩, ⟨49, 50⟩,
    [.group .bracket ⟨17, 18⟩ ⟨35, 36⟩
      [.repetition ⟨18, 19⟩ ⟨19, 20⟩ ⟨28, 29⟩
        [.binding ⟨20, 21⟩ ⟨21, 22⟩ "x" ⟨22, 23⟩ ⟨23, 28⟩ "ident"]
        (some (.compound ⟨.dotDotDot, ⟨29, 30⟩, ⟨31, 32⟩, .joint, some ⟨30, 31⟩⟩))
        .oneOrMore ⟨32, 33⟩,
       .token ⟨⟨34, 35⟩, .word "z"⟩],
     .repetition ⟨37, 38⟩ ⟨38, 39⟩ ⟨44, 45⟩
       [.binding ⟨39, 40⟩ ⟨40, 41⟩ "y" ⟨41, 42⟩ ⟨42, 44⟩ "tt"]
       (some (.compound ⟨.dotDotEq, ⟨45, 46⟩, ⟨47, 48⟩, .joint, some ⟨46, 47⟩⟩))
       .zeroOrMore ⟨48, 49⟩]⟩,
   ⟨51, 52⟩, ⟨52, 53⟩,
   ⟨.brace, ⟨54, 55⟩, ⟨78, 79⟩,
    [.group .paren ⟨55, 56⟩ ⟨67, 68⟩
      [.repetition ⟨56, 57⟩ ⟨57, 58⟩ ⟨60, 61⟩ [.reference ⟨58, 59⟩ ⟨59, 60⟩ "x"]
        (some (.compound ⟨.dotDotEq, ⟨61, 62⟩, ⟨63, 64⟩, .joint, some ⟨62, 63⟩⟩))
        .zeroOrMore ⟨64, 65⟩,
       .token ⟨⟨66, 67⟩, .word "q"⟩],
     .repetition ⟨69, 70⟩ ⟨70, 71⟩ ⟨73, 74⟩ [.reference ⟨71, 72⟩ ⟨72, 73⟩ "y"]
       (some (.compound ⟨.dotDot, ⟨74, 75⟩, ⟨75, 76⟩, .alone, none⟩)) .oneOrMore ⟨77, 78⟩]⟩⟩

set_option maxRecDepth 4096 in
example :
    (match opaqueDefinition dotCompoundSource with
    | some item => MacroRulesGrammar MacroRuleForest item ⟨item, dotCompoundArm, [], none⟩
    | none => False) := by
  cbv
  apply parseMacroRulesDefinition_iff.mp
  cbv

example : deepIssue "($($x:ident)..=?) => {}" =
    some (.parse, .expected, ⟨28, 31⟩, some ⟨31, 32⟩, "`?` repetition takes no separator") := by cbv

example : ((checked (inBody "($($x:expr)...*) => {}")).any Except.isOk) = true := by cbv

-- The missing fragment is reported at the repetition closer, before its
-- malformed separator. The dangling dollar uses the inner bracket closer.
example : deepIssue "([{ $($x:),? }]) => {}" =
    some (.parse, .expected, ⟨25, 25⟩, none, "expected matcher fragment specifier") := by cbv

example : deepIssue "() => [({ $([$])+ })]" =
    some (.parse, .expected, ⟨30, 30⟩, none,
      "expected a metavariable name or parenthesized repetition after `$`") := by cbv

example : deepIssue "([{ $()* }]) => {}" =
    some (.parse, .expected, ⟨22, 22⟩, none, "expected a nonempty matcher repetition") := by cbv

example : deepIssue "([{ $($x:tt) }]) => {}" =
    some (.parse, .expected, ⟨29, 29⟩, none, "expected macro repetition operator `*`, `+`, or `?`") := by cbv

private def rejectedEnvelope (body : String) : Prop :=
  match opaqueDefinition (inBody body) with
  | some item => ∀ result, ¬ MacroRulesGrammar ParsedMacroRuleContents item result
  | none => False

example : rejectedEnvelope "() = > {}" := by
  cbv
  intro result derives
  have parsed := parseMacroRulesDefinition_complete derives
  cbv at parsed
  cases parsed

example : rejectedEnvelope "() => {} [] => []" := by
  cbv
  intro result derives
  have parsed := parseMacroRulesDefinition_complete derives
  cbv at parsed
  cases parsed

private def issue (body : String) : Option (Phase × ErrorCode × Span × Option Span) :=
  match checked (inBody body) with
  | some (.error d) => some (d.phase, d.code, d.span, d.relatedSpan)
  | _ => none

-- Each error below first requires successful opaque item parsing.
example : [
    ("", ⟨16, 16⟩), ("hello [x]", ⟨16, 21⟩),
    ("() = > {}", ⟨19, 20⟩), ("() =/*é*/> {}", ⟨19, 20⟩),
    ("() => token", ⟨22, 27⟩), ("() =>", ⟨21, 21⟩),
    ("() => {} [] => []", ⟨25, 27⟩), ("() => {} ;;", ⟨26, 27⟩),
    ("($x) => {}", ⟨19, 19⟩), ("($x::ident) => {}", ⟨19, 20⟩),
    ("($x:) => {}", ⟨20, 20⟩), ("() => {$}", ⟨24, 24⟩), ("() => {$1}", ⟨24, 25⟩),
    ("($[x]+) => {}", ⟨18, 21⟩), ("($()*) => {}", ⟨19, 19⟩),
    ("($($x:ident),) => {}", ⟨29, 29⟩), ("($($x:ident)*=) => {}", ⟨30, 30⟩),
    ("($($x:ident)+=) => {}", ⟨30, 30⟩),
    ("($($x:ident)= >+) => {}", ⟨30, 31⟩), ("($($x:ident)=/*gap*/>+) => {}", ⟨36, 37⟩),
    ("($($x:ident)=>>+) => {}", ⟨30, 31⟩), ("($($x:ident)=>+=) => {}", ⟨30, 31⟩),
    ("($($x:ident). ..+) => {}", ⟨30, 31⟩), ("($($x:ident)../*gap*/.+) => {}", ⟨37, 38⟩),
    ("($($x:ident).. =+) => {}", ⟨31, 32⟩), ("($($x:ident)....+) => {}", ⟨31, 32⟩),
    ("($($x:ident)...=+) => {}", ⟨31, 32⟩), ("($($x:ident)..=+=) => {}", ⟨31, 32⟩),
    ("($($x:ident)::+) => {}", ⟨29, 30⟩)].all
      (fun (body, span) => issue body == some (.parse, .expected, span, none)) = true := by cbv

example : issue "($($x:ident),?) => {}" = some (.parse, .expected, ⟨28, 29⟩, some ⟨29, 30⟩) := by cbv

-- A standalone operator consumes one leaf and leaves the following plus.
example :
    (match checked (inBody "($($x:ident)* +)=>{}") with
    | some (.ok defn) => some defn.first.matcher.children
    | _ => none) =
    some [.repetition ⟨17, 18⟩ ⟨18, 19⟩ ⟨27, 28⟩
      [.binding ⟨19, 20⟩ ⟨20, 21⟩ "x" ⟨21, 22⟩ ⟨22, 27⟩ "ident"] none .zeroOrMore ⟨28, 29⟩,
      punct 30 '+'] := by cbv

example : [
    ("($x:made_up) => {}", ⟨20, 27⟩), ("() => {$$}", ⟨23, 25⟩),
    ("() => {$crate}", ⟨23, 29⟩), ("() => {${count($x)}}", ⟨23, 35⟩),
    ("($($x:ident)$*) => {}", ⟨28, 29⟩)].all
      (fun (body, span) => issue body == some (.parse, .unsupported, span, none)) = true := by cbv

-- The checked body ends at its own closer, with both the item semicolon and
-- the following item already accounted for by the general item parser.
example :
    (match parseItemFile "mod m { macro_rules! bad [()=>]; struct Tail; }" with
    | .ok ⟨_, [], [⟨_, .modItem ⟨_, _, _, .inline _ _ []
        [⟨_, .macroRulesItem item⟩, ⟨_, .structItem tail⟩]⟩⟩]⟩ =>
      match parseMacroRulesDefinition item with
      | .error d => some (d.phase, d.code, d.span, item.semiSpan, tail.name.text)
      | _ => none
    | _ => none) = some (.parse, .expected, ⟨30, 30⟩, some ⟨31, 32⟩, "Tail") := by cbv

-- Follow sets, binding identity, and repetition validity belong to later stages.
example : [
    "($x:expr [a]) => {}", "($x:ident $x:ident) => {}", "() => {$unknown}",
    "($($x:ident)*) => {$x}", "() => {$()*}"].all
      (fun body => (checked (inBody body)).any Except.isOk) = true := by cbv

end Silmaril.Languages.Rust.Frontend.MacroRulesChecks
