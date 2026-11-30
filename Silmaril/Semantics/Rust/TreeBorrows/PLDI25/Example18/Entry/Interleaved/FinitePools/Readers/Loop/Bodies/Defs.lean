module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies

open PhaseScheduler (Model)
open Callee.Read (CallCertificateAt ChildCertificate PendingAt)

structure ProgramsAt (m : Model) (placesF placesG : Sparse.Place → Prop) (depth : Bool) : Prop where
  f : CallCertificateAt m.targetProgram m.sourceProgram "f" placesF m.allowed m.scalarRel depth
  g : CallCertificateAt m.targetProgram m.sourceProgram "g" placesG m.allowed m.scalarRel depth
  childF : depth = true → ChildCertificate m.targetProgram m.sourceProgram placesF m.allowed m.scalarRel
  childG : depth = true → ChildCertificate m.targetProgram m.sourceProgram placesG m.allowed m.scalarRel
  storeSite : ∀ p, m.allowed p → PhaseScheduler.Peer.Separate m p
  zero : m.scalarRel (.integer 0) (.integer 0)

abbrev Programs (m : Model) (placesF placesG : Sparse.Place → Prop) := ProgramsAt m placesF placesG false

abbrev PhaseAt (m : Model) (placesF placesG : Sparse.Place → Prop) (depth : Bool) :=
  PhaseUsing m (PendingAt placesF m.allowed m.scalarRel depth "f" m.argFT m.argFS)
    (PendingAt placesG m.allowed m.scalarRel depth "g" m.argGT m.argGS) placesF placesG

abbrev Phase (m : Model) (placesF placesG : Sparse.Place → Prop) := PhaseAt m placesF placesG false

abbrev RelatedAt (m : Model) (placesF placesG : Sparse.Place → Prop) (depth : Bool)
    (spin : Sparse.Place) (v w : Sparse.Scalar) :=
  RelatedUsing m (Peers m.scalarRel spin v w) (PhaseAt m placesF placesG depth) (CallerCodeAt depth)

abbrev Related (m : Model) (placesF placesG : Sparse.Place → Prop) := RelatedAt m placesF placesG false

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies
