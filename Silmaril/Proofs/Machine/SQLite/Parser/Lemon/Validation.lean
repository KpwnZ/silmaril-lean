module

public import Silmaril.Machine.SQLite.Parser.Lemon.Validation.Defs
public import Silmaril.Formats.Lemon.Runtime.SourceLoop.Sequence.Thms

@[expose] public section
namespace Silmaril.Machine.SQLite.Parser.Lemon.Proofs

open Silmaril.X86 (Word)
open Silmaril.Formats.Lemon.Runtime (Parser CompleteReport)
open Silmaril.Formats.Lemon.Runtime.SourceLoop (Sequence accepted_replay)
open Silmaril.Formats.Lemon.Table (Key RuleId)
open Silmaril.Formats.Lemon.Table.Runtime (PushControl PushTable)
open Silmaril.Formats.Lemon.Semantics (SyntaxReport SourceAccepted syntaxHooks)
open Silmaril.Machine.Lemon.Compilation

variable {V W O D T : Type}
variable {spec : Spec Word Unit PushControl Key RuleId Token (Value V) W O D}
variable {native : AssemblyBag} {base : Word} {table : PushTable} {fuel : Nat}
variable {prepare : Driver.Prepare Word Unit Key Token D}
variable (bridge : InlineSyntax (T := T) spec native base table fuel)

private theorem projectCalls {tokens eof before s observations after final parser}
    (initial : bridge.represents before parser)
    (runs : Driver.Runs spec native prepare
      (Driver.pushRequests base (bridge.encode ⟨"", eof⟩) () (tokenCalls bridge.encode tokens))
      before s observations after final)
    (inlineCalls : ∀ obs ∈ observations, obs.calls = [] ∧ .overflow ∉ obs.events)
    (accepted : observations.map (fun obs => bridge.status obs.events) =
      List.replicate tokens.length .shifted ++ [.accepted]) :
    ∃ report : CompleteReport Unit Unit PushControl Key RuleId (Silmaril.Formats.Lemon.Semantics.Tree T) Unit _,
      Sequence (table.machine Silmaril.Formats.Lemon.Semantics.Tree.leaf) (syntaxHooks table).handler layout.capacity fuel ⟨"", eof⟩ ()
        (tokens.map Silmaril.Formats.Lemon.Semantics.Token.call) parser () report ∧
      report.calls.length = tokens.length + 1 ∧ report.calls.getLast?.map (·.halt) = some .accepted ∧
      report.summary.state.stack = [] ∧
      report.summary.events = observations.flatMap (fun obs => bridge.events obs.events) := by
  induction tokens generalizing before s observations after final parser with
  | nil =>
    change Driver.Runs spec native prepare [.push base (.eof (bridge.encode ⟨"", eof⟩)) ()]
      before s observations after final at runs
    cases runs with
    | cons _ step tail =>
      cases tail
      have clean := inlineCalls _ (List.mem_cons_self ..)
      obtain ⟨report, source, _, halt, events, stack⟩ :=
        bridge.push (.eof ⟨"", eof⟩) _ _ _ _ _ _ step initial clean.1 clean.2
      have accept : report.halt = .accepted := halt.trans (by simpa using accepted)
      exact ⟨.eof report, .eof source, rfl, by simpa [CompleteReport.eof] using accept,
        stack accept, by simpa [CompleteReport.eof] using events⟩
  | cons token tokens ih =>
    change Driver.Runs spec native prepare
      (.push base (encodeInput bridge.encode (Silmaril.Formats.Lemon.Semantics.Token.call token).input) () ::
        Driver.pushRequests base (bridge.encode ⟨"", eof⟩) () (tokenCalls bridge.encode tokens))
      before s observations after final at runs
    cases runs with
    | cons _ step tail =>
      simp only [List.map_cons, List.length_cons, List.replicate_succ, List.cons_append,
        List.cons.injEq] at accepted
      have clean := inlineCalls _ (List.mem_cons_self ..)
      obtain ⟨head, source, represented, halt, events, _⟩ :=
        bridge.push (Silmaril.Formats.Lemon.Semantics.Token.call token).input _ _ _ _ _ _
          step initial clean.1 clean.2
      obtain ⟨rest, seq, full, last, stack, trace⟩ :=
        ih represented tail (fun o ho => inlineCalls o (List.mem_cons_of_mem _ ho)) accepted.2
      refine ⟨.shift head rest, .shift source (halt.trans accepted.1) seq, ?_, ?_, stack, ?_⟩
      · simpa [CompleteReport.shift] using congrArg Nat.succ full
      · have nonempty : rest.calls ≠ [] := by
          intro empty
          simp [empty] at full
        simpa [CompleteReport.shift, List.getLast?_cons_of_ne_nil nonempty] using last
      · simp [CompleteReport.shift, events, trace]

theorem source_accepted_of_runs {tokens eof before s observations after final}
    (initial : bridge.represents before (Parser.init ()))
    (runs : Driver.Runs spec native prepare
      (Driver.pushRequests base (bridge.encode ⟨"", eof⟩) () (tokenCalls bridge.encode tokens))
      before s observations after final)
    (inlineCalls : ∀ obs ∈ observations, obs.calls = [] ∧ .overflow ∉ obs.events)
    (accepted : observations.map (fun obs => bridge.status obs.events) =
      List.replicate tokens.length .shifted ++ [.accepted]) :
    SourceAccepted table layout.capacity fuel tokens eof
      (observations.flatMap fun obs => bridge.events obs.events) := by
  obtain ⟨report, seq, full, last, stack, trace⟩ := projectCalls bridge initial runs inlineCalls accepted
  obtain ⟨halt, replay, concatenated⟩ :=
    accepted_replay (table.machine Silmaril.Formats.Lemon.Semantics.Tree.leaf) (syntaxHooks table) layout.capacity fuel ⟨"", eof⟩ ()
      seq (by simpa only [List.length_map] using full) last
  exact ⟨report, seq, by simp [SyntaxReport.ofPush, halt, stack, trace], replay, last, by
    rw [replay, ← concatenated, trace]⟩

end Silmaril.Machine.SQLite.Parser.Lemon.Proofs
