module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Adapter.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18 hiding Step
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Read
open PhaseScheduler (Model Slot)
open OpenCall (seq callExpr)

theorem prefix_append {program : OpenCall.Program} {a b c : Slot} {n m : Nat}
    (first : Prefix program n a b) (second : Prefix program m b c) :
    Prefix program (m + n) a c := by
  induction first with
  | done => exact second
  | advance step unique _ ih => exact .advance step unique (ih second)

theorem reader_run {program : OpenCall.Program} {s : Sparse.State}
    {name : String} {arg : Source.Result} {rest : Source.Expr} {p : Sparse.Place} {v : Sparse.Scalar}
    (next : ∀ n, n < 4 → Prefix program 1 (.inl (namedReaderExpr name p arg rest v (n + 1)), s)
      (.inl (namedReaderExpr name p arg rest v n), s)) :
    Prefix program 4 (.inl (OpenCall.seq (OpenCall.callExpr name arg) rest), s) (.inl rest, s) :=
  prefix_append (next 3 (by decide)) (prefix_append (next 2 (by decide))
    (prefix_append (next 1 (by decide)) (next 0 (by decide))))

theorem named_reader_step_of_copy {program : OpenCall.Program} {s : Sparse.State}
    {name : String} {p : Sparse.Place} {value : Sparse.Scalar} {arg : Source.Result} {rest : Source.Expr} {n : Nat}
    (installed : program name = some (Callee.Read.fn p)) (rank : n < 4) (running : rest.toResult = none)
    (copy : n = 2 → p.size = 1 ∧ s.heap p.location = some value ∧
      s.blocks.read s.calls p = some s.blocks) :
    Prefix program 1 (.inl (namedReaderExpr name p arg rest value (n + 1)), s)
      (.inl (namedReaderExpr name p arg rest value n), s) := by
  apply of_steps
  · match n with
    | 0 =>
      exact ⟨rest, s, ⟨[], _, _, rfl, rfl, .entry (.copyBind (.bind (r := .val [value]) rfl))⟩, rfl, rfl⟩
    | 1 =>
      refine ⟨_, s, ⟨[.letRhs none rest], _, _, rfl, ?_, .entry (.copyBind (.bind (r := .val [value]) rfl))⟩,
        rfl, rfl⟩
      simp [namedReaderExpr, Source.fill, Source.Frame.fill, seq, Expr.bindResult, Expr.subst, Result.toExpr]
    | 2 =>
      obtain ⟨size, heap, access⟩ := copy rfl
      have read : Source.readMem s.heap p.location.1 p.location.2 p.size = some [value] := by
        simp [size, Source.readMem, heap]
      exact ⟨_, s, ⟨[.letRhs (some "loaded") (.var "loaded"), .letRhs none rest], _, _, rfl, rfl,
        .entry (.copyBind (.copyPositive (by simp [size]) read access))⟩, rfl, rfl⟩
    | 3 =>
      refine ⟨_, s, ⟨[.letRhs none rest], _, _, rfl, ?_, .entry (.openCall (.pure (.callPS
        (name := name) (arg := arg) (fn := Callee.Read.fn p) installed)))⟩, rfl, rfl⟩
      simp [namedReaderExpr, Source.fill, Source.Frame.fill, seq, Callee.Read.fn, Callee.Read.body,
        OpenCall.Function.apply, Expr.subst]
    | n + 4 => omega
  · match n with
    | 0 => exact running
    | 1 | 2 | 3 => rfl
    | n + 4 => omega

theorem named_reader_step {program : OpenCall.Program} {s : Sparse.State}
    {name : String} {p : Sparse.Place} {value : Sparse.Scalar} {arg : Source.Result} {rest : Source.Expr} {n : Nat}
    (installed : program name = some (Callee.Read.fn p)) (rank : n < 4) (running : rest.toResult = none)
    (size : p.size = 1) (heap : s.heap p.location = some value)
    (access : s.blocks.read s.calls p = some s.blocks) :
    Prefix program 1 (.inl (namedReaderExpr name p arg rest value (n + 1)), s)
      (.inl (namedReaderExpr name p arg rest value n), s) :=
  named_reader_step_of_copy installed rank running (fun _ => ⟨size, heap, access⟩)

theorem reader_step {program : OpenCall.Program} {s : Sparse.State}
    {p : Sparse.Place} {value : Sparse.Scalar} {arg : Source.Result} {rest : Source.Expr} {n : Nat}
    (rank : n < 4) (running : rest.toResult = none)
    (size : p.size = 1) (heap : s.heap p.location = some value)
    (access : s.blocks.read s.calls p = some s.blocks) :
    Prefix (installReadF program p) 1 (.inl (readerExpr p arg rest value (n + 1)), s)
      (.inl (readerExpr p arg rest value n), s) :=
  named_reader_step (by simp [installReadF]) rank running size heap access

theorem named_reader_ranked {programT programS : OpenCall.Program} {name : String}
    {p : Sparse.Place} {t s : Sparse.State} {argT argS : Source.Result} {restT restS : Source.Expr}
    {scalarRel : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap} {loc : Location}
    (installedT : programT name = some (Callee.Read.fn p))
    (installedS : programS name = some (Callee.Read.fn p))
    (runningT : restT.toResult = none) (runningS : restS.toResult = none)
    (related : StateRel scalarRel view owners t s)
    (site : Callee.PublicStore view owners loc t s p) :
    ∃ vt vs, t.heap p.location = some vt ∧ s.heap p.location = some vs ∧ scalarRel vt vs ∧
      ∀ n, n < 4 →
        Prefix programT 1 (.inl (namedReaderExpr name p argT restT vt (n + 1)), t)
          (.inl (namedReaderExpr name p argT restT vt n), t) ∧
        Prefix programS 1 (.inl (namedReaderExpr name p argS restS vs (n + 1)), s)
          (.inl (namedReaderExpr name p argS restS vs n), s) := by
  obtain ⟨vt, ht⟩ := Option.isSome_iff_exists.mp site.allocatedT
  obtain ⟨vs, hs, rel⟩ := ((related.heap _ site.allocatedT).resolve_right site.writable) vt ht
  obtain ⟨_, treeT, fixedT⟩ := site.treeT
  obtain ⟨_, treeS, fixedS⟩ := site.treeS
  exact ⟨vt, vs, ht, hs, rel, fun n rank => ⟨
    named_reader_step installedT rank runningT site.size ht
      (Callee.Read.blocks_read_of_fixed_write site.size treeT fixedT),
    named_reader_step installedS rank runningS site.size hs
      (Callee.Read.blocks_read_of_fixed_write site.size treeS fixedS)⟩⟩

theorem reader_ranked {m : Model} {p : Sparse.Place} {t s : Sparse.State}
    (hand : Handoff m p t s) :
    ∃ vt vs, t.heap p.location = some vt ∧ s.heap p.location = some vs ∧ m.scalarRel vt vs ∧
      ∀ n, n < 4 →
        Prefix (installReadF m.targetProgram p) 1
          (.inl (readerExpr p m.argFT m.restFT vt (n + 1)), t)
          (.inl (readerExpr p m.argFT m.restFT vt n), t) ∧
        Prefix (installReadF m.sourceProgram p) 1
          (.inl (readerExpr p m.argFS m.restFS vs (n + 1)), s)
          (.inl (readerExpr p m.argFS m.restFS vs n), s) :=
  named_reader_ranked (by simp [installReadF]) (by simp [installReadF]) rfl rfl
    hand.held.world.framed.related hand.load

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read
