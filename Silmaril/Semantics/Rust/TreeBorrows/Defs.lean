module

/-!
# Sequential one-location Tree Borrows

This model follows Villani, Hostert, Dreyer and Jung, *Tree Borrows* (PLDI 2025),
<https://doi.org/10.1145/3735592>. Section 2.1 gives the tree and access direction.
Figure 1 and §§2.2–2.3 give the unprotected permission transitions and entry states.
Section 3.2 gives the implicit read for each retag, including unprotected retags.

The cell holds one initialized byte and each retag's reference covers that byte.
There are no out-of-range locations that can acquire a permission before their
first use (§3.2). All references are unprotected and the byte has no interior
mutability, so the protected rules (Fig. 2, §3.1), protector-end accesses (§3.2)
and the interior-mutability cases (Fig. 1, §2.4) are outside the action domain.
An alias with the same tag uses that tag directly, as for raw pointers in §2.3.
-/

public section
namespace Silmaril.Semantics.Rust.TreeBorrows

/-- A path from the root. Each retag appends a fresh child identifier. -/
abbrev Tag := List Nat

def Tag.root : Tag := []

inductive Permission where
  | reserved
  | unique
  | frozen
  | disabled
  deriving BEq, DecidableEq, Repr

inductive Access where
  | read
  | write
  deriving DecidableEq, Repr

/-- The direction of an access as seen by the node whose permission is updated. -/
inductive AccessRelation where
  | local
  | foreign
  deriving DecidableEq, Repr

inductive BorrowKind where
  | mutable
  | shared
  deriving Repr

inductive Action where
  | read (via : Tag)
  | write (via : Tag) (value : UInt8)
  | retag (parent : Tag) (kind : BorrowKind)
  deriving Repr

inductive Observation where
  | read (value : UInt8)
  | written
  | retagged (fresh : Tag)
  deriving BEq, Repr

inductive Fault where
  | unknownTag (tag : Tag)
  | permissionDenied (atTag : Tag) (permission : Permission)
  deriving BEq, Repr

/-- One byte and the existing tags' permissions, stored in reverse creation order. -/
structure State where
  private mk ::
  value : UInt8
  private permissions : List (Tag × Permission)

/-- Figure 1 starts the root in `Unique`. -/
def State.initial (value : UInt8) : State :=
  ⟨value, [(Tag.root, .unique)]⟩

def State.permission (s : State) (tag : Tag) : Option Permission :=
  (s.permissions.find? (fun entry => entry.1 == tag)).map Prod.snd

/-- An access is local to the node itself and every ancestor of the accessed tag (§2.1). -/
@[expose] def accessRelation (node via : Tag) : AccessRelation :=
  if node.isPrefixOf via then .local else .foreign

/-- The unprotected transitions for a byte without interior mutability (Fig. 1).
`none` denotes an edge to `E`. -/
@[expose] def transition : AccessRelation → Access → Permission → Option Permission
  | .foreign, .write, _ => some .disabled
  | .foreign, .read, .unique => some .frozen
  | .foreign, .read, permission => some permission
  | .local, _, .disabled => none
  | .local, .write, .frozen => none
  | .local, .write, .reserved => some .unique
  | .local, _, permission => some permission

private def State.applyAccess (s : State) (via : Tag) (access : Access) : Except Fault State := do
  if (s.permission via).isNone then
    throw (.unknownTag via)
  let permissions ← s.permissions.mapM fun (tag, permission) =>
    match transition (accessRelation tag via) access permission with
    | some next => pure (tag, next)
    | none => throw (.permissionDenied tag permission)
  return { s with permissions }

private def BorrowKind.initialPermission : BorrowKind → Permission
  | .mutable => .reserved
  | .shared => .frozen

/-- A successful action returns a new state and one observation. A retag inserts a child
and applies the implicit read via that child without reporting a byte read (§3.2).
A failed action returns only a fault. If several nodes would reach `E`, the diagnostic
names the first visited node in reverse creation order. `unknownTag` is a model-level
input fault for any read, write or retag parent outside the current tree. -/
def State.step (s : State) : Action → Except Fault (State × Observation)
  | .read via => do
      let next ← s.applyAccess via .read
      return (next, .read s.value)
  | .write via value => do
      let next ← s.applyAccess via .write
      return ({ next with value }, .written)
  | .retag parent kind => do
      if (s.permission parent).isNone then
        throw (.unknownTag parent)
      -- There is one entry per issued tag, and entries are never removed.
      let fresh := parent ++ [s.permissions.length]
      let extended := { s with permissions := (fresh, kind.initialPermission) :: s.permissions }
      let next ← extended.applyAccess fresh .read
      return (next, .retagged fresh)

/-- Replay in order and stop on the first fault. Successful observations occur in
action order. Faults carry no resulting state or prefix observations. -/
def State.run (s : State) : List Action → Except Fault (State × List Observation)
  | [] => .ok (s, [])
  | action :: rest => do
      let (next, observation) ← s.step action
      let (final, observations) ← next.run rest
      return (final, observation :: observations)

/-- A trace is admitted from a given state when every action succeeds. -/
def AdmittedTrace (s : State) (actions : List Action) : Prop :=
  ∃ final observations, s.run actions = .ok (final, observations)

end Silmaril.Semantics.Rust.TreeBorrows
