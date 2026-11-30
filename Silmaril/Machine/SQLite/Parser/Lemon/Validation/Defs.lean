module

public import Silmaril.Machine.SQLite.Parser.Lemon.Defs
public import Silmaril.Machine.Lemon.Compilation.Validation.Defs
public import Silmaril.Machine.Lemon.Compilation.Driver.Defs
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted.GrammarSource.Defs

/-! Translation validation for the pinned standalone parser and its syntax API. -/
@[expose] public section
namespace Silmaril.Machine.SQLite.Parser.Lemon

open Silmaril.X86 (Word)
open Silmaril.Formats.Lemon.Runtime (Parser Input Event Halt TokenCall)
open Silmaril.Formats.Lemon.Table (Key RuleId)
open Silmaril.Formats.Lemon.Table.Runtime (PushControl PushTable)
open Silmaril.Formats.Lemon.Semantics (Trace)
open Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted (Profile)
open Silmaril.Machine.Lemon.Compilation

variable {V W O D L T : Type}

/-- SQLite supplies the linked sections, table bytes, and six SysV exports of
the pinned default, growable standalone configuration. The concrete native
validator still has to prove that execution of these bytes implements the IR. -/
structure StandaloneValidation [DecidableEq L] (parseY : String) (tables : Tables) (artifact : Artifact)
    (sem : Semantics V W O D) (native : AssemblyBag) (bag : Lir.Bag Method L)
    (inst : IR.Installation Word Unit Key Token D L)
    (rep : IR.Interface Word Unit PushControl Key RuleId Token (Value V) W O D) where
  source : tables.FromSource parseY
  tablesAgree : tables.PackedAgrees
  artifactBound : artifact.Bound tables
  image : native.image = artifact.image
  code : Silmaril.Machine.Link.Contract.Extends native.code artifact.sections
  translation : Validation (sem.spec tables artifact) native bag inst rep

abbrev SyntaxParser (T : Type) := Parser Unit Unit PushControl Key (Silmaril.Formats.Lemon.Semantics.Tree T)

def encodeInput (encode : Silmaril.Formats.Lemon.Semantics.Token T → Token) :
    Input Key (Silmaril.Formats.Lemon.Semantics.Token T) → Input Key Token
  | .token key token => .token key (encode token)
  | .eof token => .eof (encode token)

def tokenCalls (encode : Silmaril.Formats.Lemon.Semantics.Token T → Token)
    (tokens : List (Silmaril.Formats.Lemon.Semantics.Token T)) : List (TokenCall Key Token Unit) :=
  tokens.map fun token => ⟨.terminal (.token token.name), encode token, ()⟩

/-- Candidate syntax observations for the fixed-capacity slice. The per-call
bridge must account for the actual input bytes, stack entries and action
effects. It is asserted only for calls without an allocator event or overflow.
The source witness has abstract syntax actions and explicit per-call fuel. -/
structure InlineSyntax (spec : Spec Word Unit PushControl Key RuleId Token (Value V) W O D)
    (native : AssemblyBag) (base : Word) (table : PushTable) (fuel : Nat) where
  sourceTable : Profile.default.source.pushTable Profile.default.normalized.logicalStateCount
    Profile.default.grammar = some table
  encode : Silmaril.Formats.Lemon.Semantics.Token T → Token
  represents : World V D W → SyntaxParser T → Prop
  inline : ∀ state parser, represents state parser →
    ∃ storage live, state.objects base = some ⟨storage, some ⟨live, .inline⟩⟩
  status : List (Event Key RuleId O) → Halt
  events : List (Event Key RuleId O) → Trace T
  push : ∀ input before call observation after final parser,
    Driver.Step spec native (.push base (encodeInput encode input) ()) before call observation after final →
    represents before parser → observation.calls = [] → .overflow ∉ observation.events →
    ∃ report, Silmaril.Formats.Lemon.Runtime.SourceLoop.BoundedPush (table.machine Silmaril.Formats.Lemon.Semantics.Tree.leaf)
        (Silmaril.Formats.Lemon.Semantics.syntaxHooks table).handler layout.capacity fuel input () parser () report ∧
      represents after report.state ∧ report.halt = status observation.events ∧
      report.events = events observation.events ∧ (report.halt = .accepted → report.state.stack = [])

end Silmaril.Machine.SQLite.Parser.Lemon
