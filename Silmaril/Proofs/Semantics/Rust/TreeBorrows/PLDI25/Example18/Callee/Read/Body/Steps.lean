module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Overwrite.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Basic
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read
open Entry.Scheduled (Step)
open Entry.Scheduled.Read (FiniteCode FiniteCodeAt PublicRead)
open OpenCall (Program ScalarRel callExpr seq overwrite overwrite_rel fixed_write)

private theorem dispatch_head {program : Program} {s : Sparse.State} {name : String}
    {arg : Source.Result} {fn : OpenCall.Function}
    (installed : program name = some fn) :
    Source.PrimStep (Entry.Allocation.Head program) (callExpr name arg) s (fn.apply arg) s [] :=
  ⟨[], _, _, rfl, rfl, .entry (.openCall (.pure (.callPS installed)))⟩

theorem dispatch {program : Program} {s : Sparse.State} {name : String}
    {arg : Source.Result} {rest : Source.Expr} {fn : OpenCall.Function}
    (installed : program name = some fn) :
    Source.PrimStep (Entry.Allocation.Head program) (seq (callExpr name arg) rest) s
      (seq (fn.apply arg) rest) s [] :=
  Source.prim_step_fill (.letRhs none rest) (dispatch_head installed)

theorem copy_head {program : Program} {s : Sparse.State} {p : Sparse.Place}
    {v : Sparse.Scalar} {binder : Option String} {body : Source.Expr}
    (size : p.size = 1)
    (heap : Source.readMem s.heap p.location.1 p.location.2 p.size = some [v])
    (access : s.blocks.read s.calls p = some s.blocks) :
    Source.PrimStep (Entry.Allocation.Head program) (.letE binder (.copy (.place p)) body) s (.letE binder (.val [v]) body) s [] :=
  ⟨[.letRhs binder body], _, _, rfl, rfl,
    .entry (.copyBind (.copyPositive (by simp [size]) heap access))⟩

theorem copy {program : Program} {s : Sparse.State} {p : Sparse.Place}
    {v : Sparse.Scalar} {binder : Option String} {body rest : Source.Expr} (size : p.size = 1)
    (heap : Source.readMem s.heap p.location.1 p.location.2 p.size = some [v])
    (access : s.blocks.read s.calls p = some s.blocks) :
    Source.PrimStep (Entry.Allocation.Head program) (seq (.letE binder (.copy (.place p)) body) rest) s
      (seq (.letE binder (.val [v]) body) rest) s [] :=
  Source.prim_step_fill (.letRhs none rest) (copy_head size heap access)

theorem bind_head {program : Program} {s : Sparse.State} {v : Sparse.Scalar}
    {binder : Option String} {body : Source.Expr} :
    Source.PrimStep (Entry.Allocation.Head program) (.letE binder (.val [v]) body) s
      (body.bindResult binder (.val [v])) s [] :=
  ⟨[], _, _, rfl, rfl, .entry (.copyBind (.bind (r := .val [v]) rfl))⟩

theorem bind {program : Program} {s : Sparse.State} {v : Sparse.Scalar}
    {binder : Option String} {body rest : Source.Expr} :
    Source.PrimStep (Entry.Allocation.Head program) (seq (.letE binder (.val [v]) body) rest) s
      (seq (body.bindResult binder (.val [v])) rest) s [] :=
  Source.prim_step_fill (.letRhs none rest) bind_head

theorem bound_thread (v : Sparse.Scalar) (rest : Source.Expr) :
    asThread (seq ((.var "loaded" : Source.Expr).bindResult (some "loaded") (.val [v])) rest) =
      .inl (seq (.val [v]) rest) := by
  simp [Expr.bindResult, Expr.subst, Expr.toResult, Result.toExpr, asThread, seq]

private theorem resume {program : Program} (s : Sparse.State) (v : Sparse.Scalar) (rest : Source.Expr) :
    Source.PrimStep (Entry.Allocation.Head program) (seq (.val [v]) rest) s rest s [] :=
  ⟨[], _, _, rfl, rfl, .entry (.copyBind (.bind (r := .val [v]) rfl))⟩

theorem store_head {program : Program} {t : Sparse.State} {p : Sparse.Place} {body : Source.Expr}
    (value : Sparse.Scalar) (size : p.size = 1) (present : (t.heap p.location).isSome = true)
    (trees : ∃ tree, t.blocks p.location.1 = some tree ∧ ProtectedWrite.write tree t.calls p = some tree) :
    Source.PrimStep (Entry.Allocation.Head program) (seq (Callee.store p value) body) t
      (seq (.val [.poison]) body) (overwrite t p.location value) [] := by
  obtain ⟨old, present⟩ := Option.isSome_iff_exists.mp present
  obtain ⟨tree, lookup, fixed⟩ := trees
  exact ⟨[.letRhs none body], _, _, rfl, rfl,
    .entry (.openCall (fixed_write size present lookup fixed))⟩

theorem store {program : Program} {t : Sparse.State} {p : Sparse.Place} {body rest : Source.Expr}
    (value : Sparse.Scalar) (size : p.size = 1) (present : (t.heap p.location).isSome = true)
    (trees : ∃ tree, t.blocks p.location.1 = some tree ∧ ProtectedWrite.write tree t.calls p = some tree) :
    Source.PrimStep (Entry.Allocation.Head program) (seq (seq (Callee.store p value) body) rest) t
      (seq (seq (.val [.poison]) body) rest) (overwrite t p.location value) [] :=
  Source.prim_step_fill (.letRhs none rest) (store_head value size present trees)

private theorem body_result {reads writes : Sparse.Place → Prop} {rel : ScalarRel}
    {depth : Bool} {eT eS : Source.Expr} {r : Source.Result}
    (pair : BodyAt reads writes rel depth eT eS) (result : eT.toResult = some r) :
    ∃ v w, eT = .val [v] ∧ eS = .val [w] ∧ rel v w := by
  cases pair with
  | ret values => exact ⟨_, _, rfl, rfl, values⟩
  | _ => cases result

private theorem named_value (name : String) (v : Sparse.Scalar) :
    (.var name : Source.Expr).bindResult (some name) (.val [v]) = .val [v] := by
  simp [Expr.bindResult, Expr.subst.eq_1, Result.toExpr]

theorem child_dispatch {program : Program} {s : Sparse.State}
    {arg : Source.Result} {fn : OpenCall.Function} (installed : program "h" = some fn) :
    Source.PrimStep (Entry.Allocation.Head program) (nestedBind (callExpr "h" arg)) s
      (nestedBind (fn.apply arg)) s [] :=
  Source.prim_step_fill (.letRhs (some "nested") (.var "nested")) (dispatch_head installed)

theorem child_return {program : Program} {s : Sparse.State} (value : Sparse.Scalar) :
    Source.PrimStep (Entry.Allocation.Head program) (nestedBind (.val [value])) s (.val [value]) s [] := by
  have step := bind_head (program := program) (s := s) (v := value)
    (binder := some "nested") (body := .var "nested")
  rw [named_value] at step
  exact step

theorem loaded_return {program : Program} {s : Sparse.State} (value : Sparse.Scalar) :
    Source.PrimStep (Entry.Allocation.Head program) (loaded value) s (.val [value]) s [] :=
  named_value "loaded" value ▸ bind_head (binder := some "loaded")

private theorem body_plan {programT programS : Program} {reads writes : Sparse.Place → Prop}
    {eT eS : Source.Expr} {t s : Sparse.State} {depth : Bool}
    {rel : ScalarRel} {view : HeapletView} {owners : CallMap} {loc : Location}
    (child : depth = true → ChildCertificate programT programS reads writes rel)
    (before : StateRel rel view owners t s)
    (sites : ∀ p, reads p → PublicRead view owners loc t s p)
    (stores : ∀ p, writes p → Callee.PublicStore view owners loc t s p)
    (relation : BodyAt reads writes rel depth eT eS) (running : eT.toResult = none) :
    ∃ outT outS t' s', Source.PrimStep (Entry.Allocation.Head programT) eT t outT t' [] ∧
      Source.PrimStep (Entry.Allocation.Head programS) eS s outS s' [] ∧
      BodyAt reads writes rel depth outT outS ∧ AccessEffect writes rel t s t' s' ∧
      StateRel rel view owners t' s' := by
  induction relation with
  | ret _ => cases running
  | @read depth p et es member tail _ =>
    obtain ⟨v, w, values, heapT, heapS, fixedT, fixedS⟩ := read_values before (sites p member)
    have size := (sites p member).store.size
    exact ⟨_, _, _, _, copy_head size heapT fixedT, copy_head size heapS fixedS,
      .discard values tail, .pure, before⟩
  | @discard depth v w et es _ tail _ =>
    exact ⟨et, es, t, s, bind_head (binder := none), bind_head (binder := none), tail, .pure, before⟩
  | last member =>
    obtain ⟨v, w, values, heapT, heapS, fixedT, fixedS⟩ := read_values before (sites _ member)
    have size := (sites _ member).store.size
    exact ⟨_, _, _, _, copy_head size heapT fixedT, copy_head size heapS fixedS, .bind values, .pure, before⟩
  | @bind depth v w values =>
    exact ⟨_, _, _, _, loaded_return v, loaded_return w, .ret values, .pure, before⟩
  | @store depth p v w et es permitted values tail _ =>
    let site := stores p permitted
    obtain ⟨_, oldT⟩ := Option.isSome_iff_exists.mp site.allocatedT
    obtain ⟨_, oldS⟩ := Option.isSome_iff_exists.mp site.allocatedS
    exact ⟨_, _, _, _, store_head v site.size site.allocatedT site.treeT,
      store_head w site.size site.allocatedS site.treeS, .stored tail, .store permitted values,
      overwrite_rel before oldT oldS values⟩
  | @stored depth et es tail _ =>
    exact ⟨et, es, t, s, bind_head (binder := none), bind_head (binder := none), tail, .pure, before⟩
  | @invoke v w values =>
    obtain ⟨fnS, atS⟩ := (child rfl).installed
    obtain ⟨fnT, atT, applyPair⟩ := (child rfl).related fnS atS
    exact ⟨_, _, _, _, child_dispatch atT, child_dispatch atS,
      .child (applyPair values), .pure, before⟩
  | @child et es pair ih =>
    cases result : et.toResult with
    | none =>
      obtain ⟨ot, os, t', s', stepT, stepS, residual, effect, state⟩ :=
        ih (by intro impossible; cases impossible) result
      exact ⟨_, _, t', s', Source.prim_step_fill (.letRhs (some "nested") (.var "nested")) stepT,
        Source.prim_step_fill (.letRhs (some "nested") (.var "nested")) stepS, .child residual, effect, state⟩
    | some r =>
      obtain ⟨v, w, rfl, rfl, values⟩ := body_result pair result
      exact ⟨_, _, _, _, child_return v, child_return w, .ret values, .pure, before⟩

theorem nextAt {programT programS : Program} {name : String} {depth : Bool} {reads writes : Sparse.Place → Prop}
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
      (∀ {peer after}, Step programT t (seq eT restT) peer after → peer = nextT ∧ after = t') ∧
      Activation.Step programS s (seq eS restS) nextS s' ∧
      CallNextAt reads writes rel depth restT restS nextT nextS ∧
      AccessEffect writes rel t s t' s' ∧ StateRel rel view owners t' s' := by
  have pairs {a b outT outS : Source.Expr} {t' s' : Sparse.State}
      (planT : Source.PrimStep (Entry.Allocation.Head programT) a t outT t' [])
      (planS : Source.PrimStep (Entry.Allocation.Head programS) b s outS s' [])
      (okT : FiniteCodeAt depth a) (okS : FiniteCodeAt depth b) :
      Activation.Step programT t a (asThread outT) t' ∧
      (∀ {peer after}, Step programT t a peer after → peer = asThread outT ∧ after = t') ∧
      Activation.Step programS s b (asThread outS) s' :=
    ⟨(checkedAt planT okT).2.1, (checkedAt planT okT).2.2, (checkedAt planS okS).2.1⟩
  cases current with
  | dispatch =>
    obtain ⟨fnS, atS⟩ := certificate.installed
    obtain ⟨fnT, atT, pair⟩ := certificate.related fnS atS
    have callCode := Entry.Scheduled.Read.outer_call_code depth known
    obtain ⟨target, unique, source⟩ :=
      pairs (dispatch (arg := argT) atT) (dispatch (arg := argS) atS) ⟨callCode _, codeT⟩ ⟨callCode _, codeS⟩
    exact ⟨_, _, _, _, target, unique, source, .running (pair argT argS), .pure, before⟩
  | body relation =>
    obtain ⟨okT, okS⟩ := codeAt relation id
    cases result : eT.toResult with
    | some r =>
      obtain ⟨v, w, rfl, rfl, values⟩ := body_result relation result
      obtain ⟨target, unique, source⟩ := pairs (resume t v restT) (resume s w restS) ⟨okT, codeT⟩ ⟨okS, codeS⟩
      exact ⟨_, _, _, _, target, unique, source, .resumed values, .pure, before⟩
    | none =>
      obtain ⟨outT, outS, t', s', stepT, stepS, residual, effect, state⟩ :=
        body_plan child before sites stores relation result
      obtain ⟨target, unique, source⟩ := pairs
        (Source.prim_step_fill (.letRhs none restT) stepT) (Source.prim_step_fill (.letRhs none restS) stepS)
        ⟨okT, codeT⟩ ⟨okS, codeS⟩
      exact ⟨_, _, t', s', target, unique, source, .running residual, effect, state⟩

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
      AccessEffect writes rel t s t' s' ∧ StateRel rel view owners t' s' :=
  nextAt known certificate (by intro impossible; cases impossible) codeT codeS before sites stores current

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
