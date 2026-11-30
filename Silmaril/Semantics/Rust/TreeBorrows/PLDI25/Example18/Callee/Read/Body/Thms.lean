module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Basic
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Steps

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read

open OpenCall (Program ScalarRel seq)
open Entry.Scheduled.Read (FiniteCode PublicRead)

/-- A pair of table entries can certify any finite sequence of public
copies followed by a named copy that returns the loaded scalar. -/
theorem read_body_certificate {target source : Program} {name : String} {allowed : Sparse.Place → Prop}
    {rel : ScalarRel} {earlier : List Sparse.Place} {last : Sparse.Place}
    (atT : target name = some (readFunction earlier last))
    (atS : source name = some (readFunction earlier last))
    (sites : ∀ p ∈ earlier, allowed p) (final : allowed last) :
    CallCertificate target source name allowed rel :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.certificate atT atS sites final

theorem body_code {allowed : Sparse.Place → Prop} {rel : ScalarRel} {t s : Source.Expr}
    (related : Body allowed rel t s) : FiniteCode t ∧ FiniteCode s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.code related

/-- Dispatch and every public copy and let reduction match at the same
point in the body. The next read uses the current heap and the previous
copy's scalar is retained in the residual syntax. Physical state is unchanged. -/
theorem body_step {programT programS : Program} {name : String} {allowed : Sparse.Place → Prop}
    {argT argS : Source.Result} {restT restS eT eS : Source.Expr} {t s : Sparse.State}
    {rel : ScalarRel} {view : HeapletView} {owners : CallMap} {loc : Location}
    (known : name = "f" ∨ name = "g")
    (certificate : CallCertificate programT programS name allowed rel)
    (codeT : FiniteCode restT) (codeS : FiniteCode restS)
    (before : StateRel rel view owners t s)
    (sites : ∀ p, allowed p → PublicRead view owners loc t s p)
    (current : Pending allowed rel name argT argS eT eS) :
    ∃ nextT nextS, Activation.Step programT t (seq eT restT) nextT t ∧
      (∀ {peer after}, Entry.Scheduled.Step programT t (seq eT restT) peer after → peer = nextT ∧ after = t) ∧
      Activation.Step programS s (seq eS restS) nextS s ∧
      CallNext allowed rel restT restS nextT nextS :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.next
    known certificate codeT codeS before sites current

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read
