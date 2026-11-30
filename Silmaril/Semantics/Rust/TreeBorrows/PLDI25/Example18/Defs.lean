module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.ProtectorEnd.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Defs

/-!
# Ending the call in PLDI 2025 Example 18

Sources are under `coq_artifact/simuliris/theories/tree_borrows/` in the
[frozen artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)
pinned in `PLDI25.Defs`. The optimized program is the target.
`examples/protected/mutable_reorder_write_up_activated_paper.v:126–136`
publishes the heaplet, empties the owned call payload, and reduces the same
`EndCall` followed by an anonymous let on both sides.
-/

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18

open ProtectorEnd

/-- The literal instance of `expr_semantics.v:EndCallBS`, after inversion of
`to_value`. Its event carries the call id. -/
inductive EndCallExprStep (heap : Sparse.Heap) :
    Source.Expr → CallId → Sparse.Heap → Source.Expr → List Source.Expr → Prop where
  | endCallBS (call : CallId) :
      EndCallExprStep heap (.endCall (.val [.callId call])) call heap (.val [.poison]) []

/-- `bor_semantics.v:EndCallIS` on sparse maps. The finite enumeration covers
the initial snapshot. The fold runs under the old call set and then the call
is removed. -/
inductive EndCallBorStep (s : Sparse.State) :
    CallId → Sparse.Blocks → List CallId → Nat → CallId → Prop where
  | endCallIS {call blocks plan} : call ∈ s.calls → plan.Covers s.blocks call →
      accessAll s.blocks s.calls call plan = some blocks →
      EndCallBorStep s call blocks (s.calls.filter (· != call)) s.nextTag s.nextCall

/-- The two head reductions at the cleanup site. `lang.v:HeadImpureS`
composes the expression and borrow steps through the same event id.
`expr_semantics.v:LetPS` discharges the continuation's anonymous let. -/
inductive BaseStep : Source.HeadRelation where
  | headImpure {e s e' event heap blocks calls nextTag nextCall spawned} :
      EndCallExprStep s.heap e event heap e' spawned →
      EndCallBorStep s event blocks calls nextTag nextCall →
      BaseStep e s e' ⟨heap, blocks, calls, nextTag, nextCall⟩ spawned
  | letPS {s binder rhs body result} : Expr.toResult rhs = some result →
      BaseStep (.letE binder rhs body) s (body.bindResult binder result) s []

abbrev Thread := Concurrent.Thread Source.Expr Source.Result
abbrev Pool := Concurrent.Pool Source.Expr Source.Result Sparse.State

@[expose] def asThread (e : Source.Expr) : Thread :=
  match e.toResult with
  | some result => .inr result
  | none => .inl e

/-- The no-fork primitive steps of this head fragment, in the interface of the
finite-pool simulation. -/
@[expose] def Step : Concurrent.Step Source.Expr Source.Result Sparse.State :=
  fun s e next s' => ∃ e', Source.PrimStep BaseStep e s e' s' [] ∧ next = asThread e'

@[expose] def exit (call : CallId) : Source.Expr :=
  .letE none (.endCall (.val [.callId call])) (.val [])

@[expose] def afterExit : Source.Expr :=
  .letE none (.val [.poison]) (.val [])

/-- Pure projection of the authoritative call map. A payload records the
(tag, location) pairs with logical ensuring access. An empty owned payload is
`some []`. -/
abbrev CallMap := CallId → Option (List (Tag × Location))

@[expose] def CallMap.erase (owners : CallMap) (call : CallId) : CallMap :=
  fun c => if c = call then none else owners c

/-- Discharge the singleton payload after its tag is made public. -/
@[expose] def CallMap.emptyPayload (owners : CallMap) (call : CallId) : CallMap :=
  fun c => if c = call then some [] else owners c

/-- Ensuring access for a tag belongs to at most one call. This projects the
cross-call tag disjointness in `logical_state.v:call_set_interp`. -/
@[expose] def CallMap.uniqueOwner (owners : CallMap) : Prop :=
  ∀ c d p q tag l r, owners c = some p → owners d = some q →
    (tag, l) ∈ p → (tag, r) ∈ q → c = d

/-- The private-location evidence in `logical_state.v:priv_loc` uses a local
target heaplet or a unique Active target heaplet with ensuring access. These
predicates summarize the tag and target heaplet lookups. -/
structure HeapletView where
  localAt : Location → Prop
  uniqueActiveAt : Tag → Location → Prop

/-- The published tag relinquishes unique Active heaplet evidence. -/
@[expose] def HeapletView.publish (view : HeapletView) (tag : Tag) : HeapletView :=
  { view with uniqueActiveAt := fun t loc => t ≠ tag ∧ view.uniqueActiveAt t loc }

@[expose] def HeapletView.privateAt (view : HeapletView) (owners : CallMap) (loc : Location) : Prop :=
  view.localAt loc ∨
    ∃ call tag payload, view.uniqueActiveAt tag loc ∧ owners call = some payload ∧ (tag, loc) ∈ payload

@[expose] def PublicAt (scalarRel : Sparse.Scalar → Sparse.Scalar → Prop)
    (target source : Sparse.Heap) (loc : Location) : Prop :=
  ∀ t, target loc = some t → ∃ s, source loc = some s ∧ scalarRel t s

/-- Pure forward state relation at cleanup, following all the clauses of
`logical_state.v:state_rel` (165–172). The token liveness clause is the part of
`call_set_interp` used to obtain a live call from ownership. -/
structure StateRel (scalarRel : Sparse.Scalar → Sparse.Scalar → Prop)
    (view : HeapletView) (owners : CallMap) (target source : Sparse.State) : Prop where
  heapDomain : ∀ loc, (source.heap loc).isSome = (target.heap loc).isSome
  blocks : BlocksEqual source.calls source.blocks target.blocks
  nextTag : source.nextTag = target.nextTag
  nextCall : source.nextCall = target.nextCall
  calls : source.calls = target.calls
  heap : ∀ loc, (target.heap loc).isSome = true →
    PublicAt scalarRel target.heap source.heap loc ∨ view.privateAt owners loc
  live : ∀ c payload, owners c = some payload → c ∈ target.calls
  uniqueOwner : owners.uniqueOwner

/-- The configuration relation for one selected step, with peer evidence in
the same form as `Concurrent.LocalSimulation.Related`. -/
structure PoolRel (scalarRel : Sparse.Scalar → Sparse.Scalar → Prop)
    (view : HeapletView) (owners : CallMap) (threadRel : Nat → Thread → Thread → Prop)
    (target source : Pool) : Prop where
  state : StateRel scalarRel view owners target.state source.state
  length : target.threads.length = source.threads.length
  threads : ∀ i t s, target.threads[i]? = some t → source.threads[i]? = some s → threadRel i t s

/-- The logical result of publication and unprotecting the public tag at the
Example 18 site (`steps_opt.v:33–41,422–428`). The token has an empty payload
and the written scalar is public. -/
structure Published (scalarRel : Sparse.Scalar → Sparse.Scalar → Prop)
    (owners : CallMap) (target source : Sparse.State) (call : CallId) (loc : Location) : Prop where
  token : owners call = some []
  publicByte : PublicAt scalarRel target.heap source.heap loc

/-- The runtime part of the single successful mutable function-entry retag
and its activation. The protected tag is Active at the example's scalar
location. The footprint tracks all initialized entries protected by this call
after the unknown calls and the source-only write. -/
structure ActivatedRetag (s : Sparse.State) (call : CallId) (tag : Tag) (loc : Location) : Prop where
  active : ∃ tree item, s.blocks loc.1 = some tree ∧ item ∈ tree ∧
    item.info.path = tag ∧ item.info.protector = some ⟨call, .strong⟩ ∧
    item.effective loc.2 = ⟨.initialized, .active⟩
  footprint : ∀ b tree, s.blocks b = some tree → ∀ item ∈ tree, ∀ off,
    item.info.protector.map Protector.call = some call →
    (item.effective off).init = .initialized → b = loc.1 ∧ off = loc.2 ∧ item.info.path = tag

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
