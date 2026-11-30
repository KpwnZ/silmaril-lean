module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read

open OpenCall (Program ScalarRel PreservesCaller seq callExpr)
open Concurrent (LocalSteps)

/-- A foreign read under a live protector conflicts the Reserved entry. The later local
write is then blocked while the protector remains live. -/
theorem foreign_reserved_conflicts {calls : List CallId} {i : Sparse.Item} {via : Tag} {off : Int}
    (foreign : (accessRelation i.info.path via).isLocal = false)
    (live : protectorActive calls i.info.protector = true)
    (old : i.effective off = ⟨.initialized, .reserved false⟩) :
    i.readAt calls via off = some ⟨.initialized, .reserved true⟩ ∧
      applyAccessPerm .write .self true ⟨.initialized, .reserved true⟩ = none :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.foreign_reserved_conflicts
    foreign live old

/-- A foreign read of an initialized Active entry under a live protector fails. -/
theorem foreign_active_read_blocked {calls : List CallId} {i : Sparse.Item} {via : Tag} {off : Int}
    (foreign : (accessRelation i.info.path via).isLocal = false)
    (live : protectorActive calls i.info.protector = true)
    (old : i.effective off = ⟨.initialized, .active⟩) :
    i.readAt calls via off = none :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.foreign_active_read_blocked
    foreign live old

/-- A successful one-byte write that fixes the sparse tree supplies a read with exactly the
same tree. This derives access from the permission table and the materialized entries. -/
theorem blocks_read_of_fixed_write {blocks : Sparse.Blocks} {calls : List CallId} {p : Sparse.Place}
    {tree : Sparse.Tree} (size : p.size = 1) (lookup : blocks p.location.1 = some tree)
    (fixed : ProtectedWrite.write tree calls p = some tree) :
    blocks.read calls p = some blocks :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.blocks_read_of_fixed_write
    size lookup fixed

/-- Read and bind the two related one-byte public values. All heap, borrow, protector and
caller-world facts remain available. -/
theorem paired_callee_load {programT programS : Program} {allowed : Sparse.Place → Prop}
    {scalarRel : ScalarRel} {view : HeapletView} {owners : CallMap} {call : CallId} {tag : Tag}
    {cell loc : Location} {phase : Permission} {t s : Sparse.State} {p : Sparse.Place}
    {restT restS : Source.Expr}
    (world : World allowed scalarRel view owners call tag cell loc phase t s) (permitted : allowed p) :
    ∃ vt vs, t.heap p.location = some vt ∧ s.heap p.location = some vs ∧ scalarRel vt vs ∧
      Activation.Step programT t (seq (body p) restT) (.inl (seq (loaded vt) restT)) t ∧
      Activation.Step programS s (seq (body p) restS) (.inl (seq (loaded vs) restS)) s ∧
      World allowed scalarRel view owners call tag cell loc phase t s ∧
      rank (loaded vt) < rank (body p) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.paired_callee_load
    world permitted

/-- Invert every actual target step of the bound load and match it with a source load. -/
theorem callee_load_match {programT programS : Program} {allowed : Sparse.Place → Prop}
    {scalarRel : ScalarRel} {view : HeapletView} {owners : CallMap} {call : CallId} {tag : Tag}
    {cell loc : Location} {phase : Permission} {t s t' : Sparse.State} {p : Sparse.Place}
    {restT restS : Source.Expr} {next : Thread}
    (world : World allowed scalarRel view owners call tag cell loc phase t s) (permitted : allowed p)
    (actual : Activation.Step programT t (seq (body p) restT) next t') :
    ∃ vt vs, t.heap p.location = some vt ∧ s.heap p.location = some vs ∧ scalarRel vt vs ∧ next = .inl (seq (loaded vt) restT) ∧ t' = t ∧
      Activation.Step programS s (seq (body p) restS) (.inl (seq (loaded vs) restS)) s ∧
      World allowed scalarRel view owners call tag cell loc phase t' s ∧
      PreservesCaller view owners loc t s t' s ∧ rank (loaded vt) < rank (body p) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.callee_load_match
    world permitted actual

/-- Dispatch to the literal load, bind its result and return the loaded value to the caller. -/
theorem complete_read_call {programT programS : Program} {allowed : Sparse.Place → Prop}
    {scalarRel : ScalarRel} {view : HeapletView} {owners : CallMap} {call : CallId} {tag : Tag}
    {cell loc : Location} {phase : Permission} {t s : Sparse.State} {p : Sparse.Place}
    {name : String} (argT argS : Source.Result) (restT restS : Source.Expr)
    (installedT : programT name = some (fn p)) (installedS : programS name = some (fn p))
    (world : World allowed scalarRel view owners call tag cell loc phase t s) (permitted : allowed p) :
    ∃ vt vs, t.heap p.location = some vt ∧ s.heap p.location = some vs ∧ scalarRel vt vs ∧
      LocalSteps (Activation.Step programT) 3 (.inl (seq (callExpr name argT) restT)) t
        (.inl (seq (.val [vt]) restT)) t ∧
      LocalSteps (Activation.Step programS) 3 (.inl (seq (callExpr name argS) restS)) s
        (.inl (seq (.val [vs]) restS)) s ∧
      Activation.Step programT t (seq (.val [vt]) restT) (asThread restT) t ∧
      Activation.Step programS s (seq (.val [vs]) restS) (asThread restS) s ∧
      World allowed scalarRel view owners call tag cell loc phase t s :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.complete_read_call
    argT argS restT restS installedT installedS world permitted

/-- The old finite callee grammar excludes the named load binding. -/
theorem read_body_not_admitted {allowed : Sparse.Place → Prop} {scalarRel : ScalarRel}
    {resultRel : OpenCall.ResultRel} {p : Sparse.Place} {source : Source.Expr} :
    ¬ Body allowed scalarRel resultRel (body p) source :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.read_body_not_admitted

/-- The named binding consumes the loaded scalar and returns that exact scalar on each side. -/
theorem callee_loaded_return_match {programT programS : Program} {t s t' : Sparse.State}
    {vt vs : Sparse.Scalar} {restT restS : Source.Expr} {next : Thread} {scalarRel : ScalarRel}
    (related : scalarRel vt vs)
    (step : Activation.Step programT t (seq (loaded vt) restT) next t') :
    next = .inl (seq (.val [vt]) restT) ∧ t' = t ∧
      Activation.Step programS s (seq (loaded vs) restS) (.inl (seq (.val [vs]) restS)) s ∧
      scalarRel vt vs ∧ rank (.val [vt]) < rank (loaded vt) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.callee_loaded_return_match
    related step

/-- At related arguments, the existing program relation cannot certify the installed reader. -/
theorem installed_reader_excluded {programT programS : Program} {allowed : Sparse.Place → Prop}
    {scalarRel : ScalarRel} {resultRel : OpenCall.ResultRel} {p : Sparse.Place} {name : String}
    {argT argS : Source.Result}
    (installedT : programT name = some (fn p)) (installedS : programS name = some (fn p))
    (args : resultRel argT argS) :
    ¬ ProgramRel programT programS allowed scalarRel resultRel :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.installed_reader_excluded
    installedT installedS args

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read
