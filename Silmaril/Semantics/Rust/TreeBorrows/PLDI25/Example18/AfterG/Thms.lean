module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.AfterG.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.AfterG

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18

/-- The source's local copy succeeds without changing the heap or the sparse
borrow map, and pure dereference exposes the exact literal write. The target
is already at its literal free. The runtime tag path identifies the numeric
tag stored in the pointer. -/
theorem after_g_to_suffix {scalarRel : OpenCall.ScalarRel}
    {view : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {call : CallId} {tag : Tag} {pointerCell : Sparse.Place} {loc : Location}
    (framed : OpenCall.FramedState scalarRel view owners call tag pointerCell.location loc .active t s)
    (cleanup : LocalCleanup t s loc pointerCell.location pointerCell.tag)
    (size : pointerCell.size = 1) :
    Concurrent.LocalSteps AfterGStep 0 (asThread (OpenCall.afterG pointerCell call true)) t
      (.inl (freeThenExit pointerCell.location pointerCell.tag call)) t ∧
    Concurrent.LocalSteps AfterGStep 2 (asThread (OpenCall.afterG pointerCell call false)) s
      (.inl (writeThenFree loc (tag.getLastD 0) pointerCell.location pointerCell.tag call)) s ∧
    tag.getLast? = some (tag.getLastD 0) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.AfterG.after_g_to_suffix framed cleanup size

/-- Use the Active frame and caller preservation from `OpenCall.resume_f_then_g`.
The resumed target can step, and each concrete first step has a five-step
source match including the local copy and dereference. The remaining match
is the existing universal suffix through call removal and the empty return. -/
theorem post_g_suffix_of_resume {scalarRel : OpenCall.ScalarRel}
    {view : HeapletView} {owners : CallMap} {beforeT beforeS t s : Sparse.State}
    {call : CallId} {tag : Tag} {pointerCell : Sparse.Place} {loc : Location}
    (framed : OpenCall.FramedState scalarRel view owners call tag pointerCell.location loc .active t s)
    (kept : OpenCall.PreservesCaller view owners loc beforeT beforeS t s)
    (owned : ProtectedScalar view owners beforeS call tag loc)
    (cleanup : LocalCleanup beforeT beforeS loc pointerCell.location pointerCell.tag)
    (targetZero : beforeT.heap loc = some (.integer 0))
    (size : pointerCell.size = 1) (zeroRel : scalarRel (.integer 0) (.integer 0)) :
    Concurrent.Reducible SuffixStep t (OpenCall.afterG pointerCell call true) ∧
    ∀ {next t'}, SuffixStep t (OpenCall.afterG pointerCell call true) next t' →
      ∃ peer s', Concurrent.LocalSteps AfterGStep 5
        (asThread (OpenCall.afterG pointerCell call false)) s peer s' ∧
        SuffixRefines
          (fun t'' s'' => StateRel scalarRel ((view.free pointerCell.location).publish tag)
            ((owners.emptyPayload call).erase call) t'' s'' ∧ PublicAt scalarRel t''.heap s''.heap loc)
          [1, 1, 1] next t' peer s' :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.AfterG.post_g_suffix_of_resume
    framed kept owned cleanup targetZero size zeroRel

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
