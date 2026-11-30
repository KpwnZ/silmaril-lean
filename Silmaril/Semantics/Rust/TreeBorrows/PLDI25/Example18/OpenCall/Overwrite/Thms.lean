module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall

theorem overwrite_domain {s : Sparse.State} {loc : Location} {old : Sparse.Scalar}
    (present : s.heap loc = some old) (value : Sparse.Scalar) (l : Location) :
    ((overwrite s loc value).heap l).isSome = (s.heap l).isSome :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.overwrite_domain present value l

theorem overwrite_wf {s : Sparse.State} {loc : Location} {old value : Sparse.Scalar}
    (wf : Source.StateWF s) (present : s.heap loc = some old) :
    Source.StateWF (overwrite s loc value) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.overwrite_wf wf present

theorem overwrite_rel {scalarRel : ScalarRel} {view : HeapletView} {owners : CallMap}
    {t s : Sparse.State} {loc : Location} {oldT oldS newT newS : Sparse.Scalar}
    (related : StateRel scalarRel view owners t s)
    (presentT : t.heap loc = some oldT) (presentS : s.heap loc = some oldS)
    (values : scalarRel newT newS) :
    StateRel scalarRel view owners (overwrite t loc newT) (overwrite s loc newS) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.overwrite_rel related presentT presentS values

theorem fixed_write {program : Program} {s : Sparse.State} {p : Sparse.Place}
    {old value : Sparse.Scalar} {tree : Sparse.Tree}
    (size : p.size = 1) (present : s.heap p.location = some old)
    (block : s.blocks p.location.1 = some tree)
    (write : ProtectedWrite.write tree s.calls p = some tree) :
    Head program (.write (.place p) (.val [value])) s (.val [.poison])
      (overwrite s p.location value) [] :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.fixed_write size present block write

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall
