module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Overwrite.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Basic

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read
open Entry.Scheduled (Step)
open Entry.Scheduled.Read (FiniteCode PublicRead codeRank)
open OpenCall (Program ScalarRel callExpr seq overwrite overwrite_rel fixed_write)

theorem dispatch {program : Program} {s : Sparse.State} {name : String}
    {arg : Source.Result} {rest : Source.Expr} {fn : OpenCall.Function}
    (installed : program name = some fn) :
    Source.PrimStep (Entry.Allocation.Head program) (seq (callExpr name arg) rest) s
      (seq (fn.apply arg) rest) s [] :=
  ⟨[.letRhs none rest], _, _, rfl, rfl, .entry (.openCall (.pure (.callPS installed)))⟩

theorem copy {program : Program} {s : Sparse.State} {p : Sparse.Place}
    {v : Sparse.Scalar} {binder : Option String} {body rest : Source.Expr}
    (size : p.size = 1)
    (heap : Source.readMem s.heap p.location.1 p.location.2 p.size = some [v])
    (access : s.blocks.read s.calls p = some s.blocks) :
    Source.PrimStep (Entry.Allocation.Head program) (seq (.letE binder (.copy (.place p)) body) rest) s
      (seq (.letE binder (.val [v]) body) rest) s [] :=
  ⟨[.letRhs binder body, .letRhs none rest], _, _, rfl, rfl,
    .entry (.copyBind (.copyPositive (by simp [size]) heap access))⟩

theorem bind {program : Program} {s : Sparse.State} {v : Sparse.Scalar}
    {binder : Option String} {body rest : Source.Expr} :
    Source.PrimStep (Entry.Allocation.Head program) (seq (.letE binder (.val [v]) body) rest) s
      (seq (body.bindResult binder (.val [v])) rest) s [] :=
  ⟨[.letRhs none rest], _, _, rfl, rfl, .entry (.copyBind (.bind (r := .val [v]) rfl))⟩

theorem bound_thread (v : Sparse.Scalar) (rest : Source.Expr) :
    asThread (seq ((.var "loaded" : Source.Expr).bindResult (some "loaded") (.val [v])) rest) =
      .inl (seq (.val [v]) rest) := by
  simp [Expr.bindResult, Expr.subst, Expr.toResult, Result.toExpr, asThread, seq]

private theorem resume {program : Program} (s : Sparse.State) (v : Sparse.Scalar) (rest : Source.Expr) :
    Source.PrimStep (Entry.Allocation.Head program) (seq (.val [v]) rest) s rest s [] :=
  ⟨[], _, _, rfl, rfl, .entry (.copyBind (.bind (r := .val [v]) rfl))⟩

theorem store {program : Program} {t : Sparse.State} {p : Sparse.Place} {body rest : Source.Expr}
    (value : Sparse.Scalar) (size : p.size = 1) (present : (t.heap p.location).isSome = true)
    (trees : ∃ tree, t.blocks p.location.1 = some tree ∧ ProtectedWrite.write tree t.calls p = some tree) :
    Source.PrimStep (Entry.Allocation.Head program) (seq (seq (Callee.store p value) body) rest) t
      (seq (seq (.val [.poison]) body) rest) (overwrite t p.location value) [] := by
  obtain ⟨old, present⟩ := Option.isSome_iff_exists.mp present
  obtain ⟨tree, lookup, fixed⟩ := trees
  exact ⟨[.letRhs none body, .letRhs none rest], _, _, rfl, rfl,
    .entry (.openCall (fixed_write size present lookup fixed))⟩

theorem nextUsing {programT programS : Program} {name : String} {reads writes : Sparse.Place → Prop}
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
      (∀ {peer after}, Step programT t (seq eT restT) peer after → peer = nextT ∧ after = t') ∧
      Activation.Step programS s (seq eS restS) nextS s' ∧
      CallNextUsing reads writes rel restT restS nextT nextS ∧
      AccessEffect writes rel t s t' s' ∧ StateRel rel view owners t' s' := by
  have pairs {a b outT outS : Source.Expr} {t' s' : Sparse.State}
      (planT : Source.PrimStep (Entry.Allocation.Head programT) a t outT t' [])
      (planS : Source.PrimStep (Entry.Allocation.Head programS) b s outS s' [])
      (okT : FiniteCode a) (okS : FiniteCode b) :
      Activation.Step programT t a (asThread outT) t' ∧
      (∀ {peer after}, Step programT t a peer after → peer = asThread outT ∧ after = t') ∧
      Activation.Step programS s b (asThread outS) s' :=
    ⟨(checked planT okT).2.1, (checked planT okT).2.2, (checked planS okS).2.1⟩
  cases current with
  | dispatch =>
    obtain ⟨fnS, atS⟩ := certificate.installed
    obtain ⟨fnT, atT, pair⟩ := certificate.related fnS atS
    have callCode (arg : Source.Result) : FiniteCode (callExpr name arg) := by
      exact ⟨by rcases known with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl, by cases arg <;> rfl⟩
    obtain ⟨target, unique, source⟩ :=
      pairs (dispatch (arg := argT) atT) (dispatch (arg := argS) atS) ⟨callCode _, codeT⟩ ⟨callCode _, codeS⟩
    exact ⟨_, _, _, _, target, unique, source, .running (pair argT argS), .pure, before⟩
  | body relation =>
    have okT : FiniteCode (seq eT restT) := ⟨(code relation).1, codeT⟩
    have okS : FiniteCode (seq eS restS) := ⟨(code relation).2, codeS⟩
    cases relation with
    | @ret v w values =>
      obtain ⟨target, unique, source⟩ := pairs (resume t v restT) (resume s w restS) okT okS
      exact ⟨_, _, _, _, target, unique, source, .resumed values, .pure, before⟩
    | @read p et es member tail =>
      obtain ⟨v, w, values, heapT, heapS, fixedT, fixedS⟩ := read_values before (sites p member)
      have size := (sites p member).store.size
      obtain ⟨target, unique, source⟩ := pairs
        (copy (binder := none) (body := et) size heapT fixedT)
        (copy (binder := none) (body := es) size heapS fixedS) okT okS
      exact ⟨_, _, _, _, target, unique, source, .running (.discard values tail), .pure, before⟩
    | @discard v w et es _ tail =>
      obtain ⟨target, unique, source⟩ := pairs
        (bind (binder := none) (body := et) (v := v))
        (bind (binder := none) (body := es) (v := w)) okT okS
      have tRun : asThread (seq (et.bindResult none (.val [v])) restT) = .inl (seq et restT) := rfl
      have sRun : asThread (seq (es.bindResult none (.val [w])) restS) = .inl (seq es restS) := rfl
      exact ⟨_, _, _, _, target, unique, source, tRun.symm ▸ sRun.symm ▸ .running tail, .pure, before⟩
    | @last p member =>
      obtain ⟨v, w, values, heapT, heapS, fixedT, fixedS⟩ := read_values before (sites p member)
      have size := (sites p member).store.size
      obtain ⟨target, unique, source⟩ := pairs
        (copy (binder := some "loaded") (body := .var "loaded") size heapT fixedT)
        (copy (binder := some "loaded") (body := .var "loaded") size heapS fixedS) okT okS
      exact ⟨_, _, _, _, target, unique, source, .running (.bind values), .pure, before⟩
    | @bind v w values =>
      obtain ⟨target, unique, source⟩ := pairs
        (bind (binder := some "loaded") (body := .var "loaded") (v := v))
        (bind (binder := some "loaded") (body := .var "loaded") (v := w)) okT okS
      exact ⟨_, _, _, _, target, unique, source,
        (bound_thread v restT).symm ▸ (bound_thread w restS).symm ▸ .running (.ret values), .pure, before⟩
    | @store p v w et es permitted values tail =>
      let site := stores p permitted
      obtain ⟨target, unique, source⟩ := pairs
        (store (body := et) v site.size site.allocatedT site.treeT)
        (store (body := es) w site.size site.allocatedS site.treeS) okT okS
      obtain ⟨_, oldT⟩ := Option.isSome_iff_exists.mp site.allocatedT
      obtain ⟨_, oldS⟩ := Option.isSome_iff_exists.mp site.allocatedS
      exact ⟨_, _, _, _, target, unique, source, .running (.stored tail), .store permitted values,
        overwrite_rel before oldT oldS values⟩
    | @stored et es tail =>
      obtain ⟨target, unique, source⟩ := pairs
        (bind (binder := none) (body := et) (v := .poison))
        (bind (binder := none) (body := es) (v := .poison)) okT okS
      exact ⟨_, _, _, _, target, unique, source, .running tail, .pure, before⟩

theorem next {programT programS : Program} {name : String} {allowed : Sparse.Place → Prop}
    {argT argS : Source.Result} {restT restS eT eS : Source.Expr} {t s : Sparse.State}
    {rel : ScalarRel} {view : HeapletView} {owners : CallMap} {loc : Location}
    (known : name = "f" ∨ name = "g")
    (certificate : CallCertificate programT programS name allowed rel)
    (codeT : FiniteCode restT) (codeS : FiniteCode restS)
    (before : StateRel rel view owners t s)
    (sites : ∀ p, allowed p → PublicRead view owners loc t s p)
    (current : Pending allowed rel name argT argS eT eS) :
    ∃ nextT nextS, Activation.Step programT t (seq eT restT) nextT t ∧
      (∀ {peer after}, Step programT t (seq eT restT) peer after → peer = nextT ∧ after = t) ∧
      Activation.Step programS s (seq eS restS) nextS s ∧
      CallNext allowed rel restT restS nextT nextS := by
  obtain ⟨_, _, _, _, target, unique, source, after, effect, _⟩ :=
    nextUsing known certificate codeT codeS before sites (fun _ impossible => impossible.elim) current
  cases effect with
  | pure => exact ⟨_, _, target, unique, source, after⟩
  | store impossible _ => exact impossible.elim

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body
