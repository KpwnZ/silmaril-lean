module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies

open PhaseScheduler (Model)
open Callee.Read (CallCertificate Pending)

structure Programs (m : Model) (placesF placesG : Sparse.Place → Prop) : Prop where
  f : CallCertificate m.targetProgram m.sourceProgram "f" placesF m.scalarRel
  g : CallCertificate m.targetProgram m.sourceProgram "g" placesG m.scalarRel
  otherBlock : ∀ p, m.allowed p → p.location.1 ≠ m.loc.1
  zero : m.scalarRel (.integer 0) (.integer 0)

abbrev Phase (m : Model) (placesF placesG : Sparse.Place → Prop) :=
  PhaseUsing m (Pending placesF m.scalarRel "f" m.argFT m.argFS)
    (Pending placesG m.scalarRel "g" m.argGT m.argGS) placesF placesG

abbrev Related (m : Model) (placesF placesG : Sparse.Place → Prop) (spin : Sparse.Place) (v w : Sparse.Scalar) :=
  RelatedUsing m (Peers m.scalarRel spin v w) (Phase m placesF placesG) CallerCode

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies
