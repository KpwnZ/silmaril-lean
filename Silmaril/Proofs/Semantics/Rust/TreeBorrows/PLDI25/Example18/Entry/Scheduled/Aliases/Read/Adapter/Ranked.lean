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

theorem reader_step {program : OpenCall.Program} {s : Sparse.State}
    {p : Sparse.Place} {value : Sparse.Scalar} {arg : Source.Result} {rest : Source.Expr} {n : Nat}
    (rank : n < 4) (running : rest.toResult = none)
    (size : p.size = 1) (heap : s.heap p.location = some value)
    (access : s.blocks.read s.calls p = some s.blocks) :
    Prefix (installReadF program p) 1 (.inl (readerExpr p arg rest value (n + 1)), s)
      (.inl (readerExpr p arg rest value n), s) := by
  apply of_steps
  · have read : Source.readMem s.heap p.location.1 p.location.2 p.size = some [value] := by
      simp [size, Source.readMem, heap]
    match n with
    | 0 =>
      exact ⟨rest, s, ⟨[], _, _, rfl, rfl, .entry (.copyBind (.bind (r := .val [value]) rfl))⟩, rfl, rfl⟩
    | 1 =>
      refine ⟨_, s, ⟨[.letRhs none rest], _, _, rfl, ?_, .entry (.copyBind (.bind (r := .val [value]) rfl))⟩,
        rfl, rfl⟩
      simp [readerExpr, Source.fill, Source.Frame.fill, seq, Expr.bindResult, Expr.subst, Result.toExpr]
    | 2 =>
      exact ⟨_, s, ⟨[.letRhs (some "loaded") (.var "loaded"), .letRhs none rest], _, _, rfl, rfl,
        .entry (.copyBind (.copyPositive (by simp [size]) read access))⟩, rfl, rfl⟩
    | 3 =>
      refine ⟨_, s, ⟨[.letRhs none rest], _, _, rfl, ?_, .entry (.openCall (.pure (.callPS
        (name := "f") (arg := arg) (fn := Callee.Read.fn p) (by simp [installReadF]))))⟩, rfl, rfl⟩
      simp [readerExpr, Source.fill, Source.Frame.fill, seq, Callee.Read.fn, Callee.Read.body,
        OpenCall.Function.apply, Expr.subst]
    | n + 4 => omega
  · match n with
    | 0 => exact running
    | 1 | 2 | 3 => rfl
    | n + 4 => omega

theorem reader_ranked {m : Model} {p : Sparse.Place} {t s : Sparse.State}
    (hand : Handoff m p t s) :
    ∃ vt vs, t.heap p.location = some vt ∧ s.heap p.location = some vs ∧ m.scalarRel vt vs ∧
      ∀ n, n < 4 →
        Prefix (installReadF m.targetProgram p) 1
          (.inl (readerExpr p m.argFT m.restFT vt (n + 1)), t)
          (.inl (readerExpr p m.argFT m.restFT vt n), t) ∧
        Prefix (installReadF m.sourceProgram p) 1
          (.inl (readerExpr p m.argFS m.restFS vs (n + 1)), s)
          (.inl (readerExpr p m.argFS m.restFS vs n), s) := by
  let site := hand.load
  obtain ⟨vt, ht⟩ := Option.isSome_iff_exists.mp site.allocatedT
  obtain ⟨vs, hs, rel⟩ :=
    ((hand.held.world.framed.related.heap _ site.allocatedT).resolve_right site.writable) vt ht
  obtain ⟨_, treeT, fixedT⟩ := site.treeT
  obtain ⟨_, treeS, fixedS⟩ := site.treeS
  exact ⟨vt, vs, ht, hs, rel, fun n rank => ⟨
    reader_step rank rfl site.size ht (Callee.Read.blocks_read_of_fixed_write site.size treeT fixedT),
    reader_step rank rfl site.size hs (Callee.Read.blocks_read_of_fixed_write site.size treeS fixedS)⟩⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read
