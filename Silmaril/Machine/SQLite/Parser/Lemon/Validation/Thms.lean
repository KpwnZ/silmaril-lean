module

public import Silmaril.Machine.SQLite.Parser.Lemon.Validation.Defs
import Silmaril.Proofs.Machine.SQLite.Parser.Lemon.Validation
import Silmaril.Machine.Lemon.Compilation.Validation.Thms
import Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted.GrammarSource.Thms

namespace Silmaril.Machine.SQLite.Parser.Lemon

open Silmaril.X86 (Word)
open Silmaril.Formats.Lemon.Runtime (Parser)
open Silmaril.Formats.Lemon.Table (Key RuleId)
open Silmaril.Formats.Lemon.Table.Runtime (PushControl)
open Silmaril.Formats.Lemon.Semantics (SourceAccepted)
open Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted (GrammarDerivation Profile)
open Silmaril.Machine.Lemon.Compilation

variable {V W O D L T : Type}

/-- Changing the linked artifact does not change the grammar and action
contract against which the canonical IR is proved. -/
public theorem Semantics.grammar_artifact_independent (sem : Semantics V W O D)
    (tables : Tables) (a b : Artifact) : (sem.spec tables a).grammar = (sem.spec tables b).grammar :=
  rfl

/-- A proof of the canonical bag can be reused to establish the existing
standalone SQLite contract for each independently validated build. -/
public theorem StandaloneValidation.sound [DecidableEq L]
    {parseY tables artifact} {sem : Semantics V W O D} {native bag inst rep}
    (validated : StandaloneValidation parseY tables artifact sem native (L := L) bag inst rep)
    (correct : IR.BagContract (sem.spec tables artifact).grammar rep bag inst) :
    ValidStandaloneCompilation parseY tables artifact sem := by
  refine ⟨validated.source, validated.tablesAgree, validated.artifactBound, ?_⟩
  simpa only [validated.image] using (validated.translation.sound correct).toValidCompilation

/-- Compose the per-push witnesses into the exact source report for an
observed clean stream, including the final EOF and ordered syntax events. -/
public theorem InlineSyntax.source_accepted_of_runs {spec : Spec Word Unit PushControl Key RuleId Token (Value V) W O D}
    {native base table fuel prepare tokens eof before s observations after final}
    (bridge : InlineSyntax (T := T) spec native base table fuel)
    (initial : bridge.represents before (Parser.init ()))
    (runs : Driver.Runs spec native prepare
      (Driver.pushRequests base (bridge.encode ⟨"", eof⟩) () (tokenCalls bridge.encode tokens))
      before s observations after final)
    (inlineCalls : ∀ obs ∈ observations, obs.calls = [] ∧ .overflow ∉ obs.events)
    (accepted : observations.map (fun obs => bridge.status obs.events) =
      List.replicate tokens.length .shifted ++ [.accepted]) :
    SourceAccepted table layout.capacity fuel tokens eof
      (observations.flatMap fun obs => bridge.events obs.events) :=
  Proofs.source_accepted_of_runs bridge initial runs inlineCalls accepted

/-- An observed clean stream has the pinned grammar derivation, with the
same ordered syntax events and original token yield. The agreement premise
supplies a bounded source return for each actual push in the inline slice. -/
public theorem InlineSyntax.grammar_of_runs {spec : Spec Word Unit PushControl Key RuleId Token (Value V) W O D}
    {native base table fuel prepare tokens eof before s observations after final}
    (bridge : InlineSyntax (T := T) spec native base table fuel)
    (initial : bridge.represents before (Parser.init ()))
    (runs : Driver.Runs spec native prepare
      (Driver.pushRequests base (bridge.encode ⟨"", eof⟩) () (tokenCalls bridge.encode tokens))
      before s observations after final)
    (inlineCalls : ∀ obs ∈ observations, obs.calls = [] ∧ .overflow ∉ obs.events)
    (accepted : observations.map (fun obs => bridge.status obs.events) =
      List.replicate tokens.length .shifted ++ [.accepted]) :
    GrammarDerivation .default layout.capacity fuel tokens eof
      (observations.flatMap fun obs => bridge.events obs.events) := by
  apply (Profile.default.source_accepted_iff_grammar_derivation (capacity := layout.capacity) (by decide) fuel tokens eof _).mp
  rw [bridge.sourceTable]
  exact bridge.source_accepted_of_runs initial runs inlineCalls accepted

end Silmaril.Machine.SQLite.Parser.Lemon
