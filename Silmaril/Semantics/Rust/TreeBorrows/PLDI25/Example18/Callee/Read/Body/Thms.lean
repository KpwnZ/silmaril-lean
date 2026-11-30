module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Basic
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scope

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read

open OpenCall (Program ScalarRel seq)
open Entry.Scheduled.Read (FiniteCode FiniteCodeAt PublicRead)

/-- A pair of table entries can certify any finite sequence of public
copies followed by a named copy that returns the loaded scalar. -/
theorem read_body_certificate {target source : Program} {name : String} {allowed : Sparse.Place → Prop}
    {rel : ScalarRel} {earlier : List Sparse.Place} {last : Sparse.Place}
    (atT : target name = some (readFunction earlier last))
    (atS : source name = some (readFunction earlier last))
    (sites : ∀ p ∈ earlier, allowed p) (final : allowed last) :
    CallCertificate target source name allowed rel :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.certificate atT atS sites final

theorem body_code {reads writes : Sparse.Place → Prop} {rel : ScalarRel} {t s : Source.Expr}
    (related : BodyUsing reads writes rel t s) : FiniteCode t ∧ FiniteCode s :=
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

/-- Match each actual target callee transition by a source transition,
including the paired public overwrite. The successor states remain related. -/
theorem body_step_with_stores {programT programS : Program} {name : String} {reads writes : Sparse.Place → Prop}
    {argT argS : Source.Result} {restT restS eT eS : Source.Expr} {t s : Sparse.State}
    {rel : ScalarRel} {view : HeapletView} {owners : CallMap} {loc : Location}
    (known : name = "f" ∨ name = "g")
    (certificate : CallCertificateUsing programT programS name reads writes rel)
    (codeT : FiniteCode restT) (codeS : FiniteCode restS)
    (before : StateRel rel view owners t s)
    (sites : ∀ p, reads p → PublicRead view owners loc t s p)
    (stores : ∀ p, writes p → Callee.PublicStore view owners loc t s p)
    (current : PendingUsing reads writes rel name argT argS eT eS) :
    ∃ nextT nextS t' s', Activation.Step programT t (seq eT restT) nextT t' ∧
      (∀ {peer after}, Entry.Scheduled.Step programT t (seq eT restT) peer after → peer = nextT ∧ after = t') ∧
      Activation.Step programS s (seq eS restS) nextS s' ∧
      CallNextUsing reads writes rel restT restS nextT nextS ∧
      AccessEffect writes rel t s t' s' ∧ StateRel rel view owners t' s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.nextUsing
    known certificate codeT codeS before sites stores current

theorem body_codeAt {reads writes : Sparse.Place → Prop} {rel : ScalarRel} {t s : Source.Expr}
    {depth nested : Bool} (related : BodyAt reads writes rel depth t s) (admits : depth = true → nested = true) :
    FiniteCodeAt nested t ∧ FiniteCodeAt nested s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.codeAt related admits

/-- Match a real selected body step, including the certified child dispatch
and binding of the child's actual result into the parent. -/
theorem body_stepAt {programT programS : Program} {name : String} {depth : Bool} {reads writes : Sparse.Place → Prop}
    {argT argS : Source.Result} {restT restS eT eS : Source.Expr} {t s : Sparse.State}
    {rel : ScalarRel} {view : HeapletView} {owners : CallMap} {loc : Location}
    (known : name = "f" ∨ name = "g")
    (certificate : CallCertificateAt programT programS name reads writes rel depth)
    (child : depth = true → ChildCertificate programT programS reads writes rel)
    (codeT : FiniteCodeAt depth restT) (codeS : FiniteCodeAt depth restS)
    (before : StateRel rel view owners t s)
    (sites : ∀ p, reads p → PublicRead view owners loc t s p)
    (stores : ∀ p, writes p → Callee.PublicStore view owners loc t s p)
    (current : PendingAt reads writes rel depth name argT argS eT eS) :
    ∃ nextT nextS t' s', Activation.Step programT t (seq eT restT) nextT t' ∧
      (∀ {peer after}, Entry.Scheduled.Step programT t (seq eT restT) peer after → peer = nextT ∧ after = t') ∧
      Activation.Step programS s (seq eS restS) nextS s' ∧
      CallNextAt reads writes rel depth restT restS nextT nextS ∧
      AccessEffect writes rel t s t' s' ∧ StateRel rel view owners t' s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.nextAt
    known certificate child codeT codeS before sites stores current

/-- All admitted body steps preserve the inherited runtime call scope.
The physical heap may change through a paired public store. -/
theorem effect_scope {writes : Sparse.Place → Prop} {rel : ScalarRel} {t s t' s' : Sparse.State}
    (effect : AccessEffect writes rel t s t' s') :
    t'.calls = t.calls ∧ s'.calls = s.calls ∧ t'.nextCall = t.nextCall ∧ s'.nextCall = s.nextCall := by
  cases effect <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Explicit scope opening under the two evaluation contexts adds an empty
child token and retains the parent's framed world and public store permits.
It is a combined-runtime step outside the current activation adapter. -/
theorem explicit_child_open {programT programS : Program} {writes : Sparse.Place → Prop}
    {rel : ScalarRel} {view : HeapletView} {owners : CallMap} {call : CallId} {tag : Tag}
    {cell loc : Location} {phase : Permission} {t s : Sparse.State}
    (world : Callee.World writes rel view owners call tag cell loc phase t s)
    (wfT : Source.StateWF t) (bound : Entry.OwnersBelow owners s.nextTag)
    (framesT framesS : List Source.Frame) :
    Entry.Scheduled.Step programT t (Source.fill framesT .initCall)
      (asThread (Source.fill framesT (.val [.callId s.nextCall]))) (Entry.initCall t) ∧
    Entry.Scheduled.Step programS s (Source.fill framesS .initCall)
      (asThread (Source.fill framesS (.val [.callId s.nextCall]))) (Entry.initCall s) ∧
    Callee.World writes rel view (Entry.ownCall owners s.nextCall []) call tag cell loc phase (Entry.initCall t) (Entry.initCall s) ∧
    Entry.FreshEntryCall (Entry.ownCall owners s.nextCall []) (Entry.initCall s) s.nextCall ∧
    call ≠ s.nextCall ∧
    ¬ Concurrent.Reducible (Activation.Step programT) t (Source.fill framesT .initCall) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.explicit_child_open
    world wfT bound framesT framesS

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read
