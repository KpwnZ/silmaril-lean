module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Aliases.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected

open PhaseScheduler (Model)
open Entry (ownCall reservedChild)

abbrev Parent (m : Model) :=
  Callee.World m.allowed m.scalarRel m.view m.owners m.call m.tag m.cell.location m.loc (.reserved false)

abbrev Empty (m : Model) (child : CallId) :=
  OpenWorld m.allowed m.scalarRel m.view m.owners m.call child m.tag m.cell.location m.loc (.reserved false)

/-- The child reborrows a common public root. The parent referent, parent
temporary, and every certified store use other allocations. -/
structure Site (m : Model) (loc : Location) (old : Sparse.NumericTag)
    (root : Sparse.Item) (t s : Sparse.State) : Prop where
  referent : loc.1 ≠ m.loc.1
  cell : loc.1 ≠ m.cell.location.1
  publicByte : ¬ m.view.privateAt m.owners loc
  allocated : (s.heap loc).isSome = true
  target : t.blocks loc.1 = some [root]
  source : s.blocks loc.1 = some [root]
  tag : root.info.tag = old
  otherStores : ∀ p, m.allowed p → p.location.1 ≠ loc.1

@[expose] def redex (loc : Location) (old : Sparse.NumericTag) (child : CallId) : Source.Expr :=
  .retag (.val [.pointer loc old]) (.val [.callId child]) .mutable false 1 .fnEntry

@[expose] def childTree (root : Sparse.Item) (loc : Location)
    (old via : Sparse.NumericTag) (child : CallId) : Sparse.Tree :=
  [root, reservedChild [old] via child loc.2]

abbrev ChildOwners (m : Model) (loc : Location) (old via : Sparse.NumericTag) (child : CallId) :=
  ownCall m.owners child [([old, via], loc)]

/-- The exact Reserved child tree and the absence of child protectors on
all other allocations. The paired owner and parent frame are carried by
`world`, including the real, still-live parent protector. -/
structure Live (m : Model) (loc : Location) (old via : Sparse.NumericTag)
    (child : CallId) (root : Sparse.Item) (t s : Sparse.State) : Prop where
  world : Callee.World m.allowed m.scalarRel m.view (ChildOwners m loc old via child) m.call
    m.tag m.cell.location m.loc (.reserved false) t s
  targetWF : Source.StateWF t
  outside : m.owners child = none
  parent : m.call ≠ child
  target : t.blocks loc.1 = some (childTree root loc old via child)
  source : s.blocks loc.1 = some (childTree root loc old via child)
  rootPath : root.info.path = [old]
  rootClear : root.info.protector = none
  rootActive : root.entries loc.2 = some ⟨.initialized, .active⟩
  targetOther : ∀ b tree, b ≠ loc.1 → t.blocks b = some tree →
    ∀ item ∈ tree, item.info.protector.map Protector.call ≠ some child
  sourceOther : ∀ b tree, b ≠ loc.1 → s.blocks b = some tree →
    ∀ item ∈ tree, item.info.protector.map Protector.call ≠ some child
  targetFootprint : Entry.ReservedRetag t child [old, via] loc
  sourceFootprint : Entry.ReservedRetag s child [old, via] loc
  publicByte : PublicAt m.scalarRel t.heap s.heap loc
  otherStores : ∀ p, m.allowed p → p.location.1 ≠ loc.1

/-- The concrete paired retag and its unique target successor. -/
abbrev Acquires (m : Model) (loc : Location) (old : Sparse.NumericTag)
    (child : CallId) (root : Sparse.Item) (t s : Sparse.State) (framesT framesS : List Source.Frame) :=
  let v := Sparse.Scalar.pointer loc s.nextTag
  let t' := Entry.retagRoot t loc old child root
  let s' := Entry.retagRoot s loc old child root
  Entry.Scheduled.Step m.targetProgram t (Source.fill framesT (redex loc old child))
    (asThread (Source.fill framesT (.val [v]))) t' ∧
  (∀ {next after}, Entry.Scheduled.Step m.targetProgram t (Source.fill framesT (redex loc old child)) next after →
    next = asThread (Source.fill framesT (.val [v])) ∧ after = t') ∧
  Entry.Scheduled.Step m.sourceProgram s (Source.fill framesS (redex loc old child))
    (asThread (Source.fill framesS (.val [v]))) s' ∧
  Live m loc old s.nextTag child root t' s'

/-- The runtime forgets the live call, making its strong protector
inactive. The tree item and its historical protector ID are retained. -/
structure Released (child : CallId) (t s : Sparse.State) : Prop where
  targetEnded : child ∉ t.calls
  sourceEnded : child ∉ s.calls
  targetInactive : strongProtectorActive t.calls (some ⟨child, .strong⟩) = false
  sourceInactive : strongProtectorActive s.calls (some ⟨child, .strong⟩) = false

/-- The parent allocations needed to resume its Reserved phase. -/
structure ParentMemory (m : Model) (before after : Sparse.State) : Prop where
  referent : after.blocks m.loc.1 = before.blocks m.loc.1
  pointerTree : after.blocks m.cell.location.1 = before.blocks m.cell.location.1
  pointerBytes : ∀ off, after.heap (m.cell.location.1, off) = before.heap (m.cell.location.1, off)

/-- The literal close on a Reserved leaf, including the unique target
successor and the restored parent world. -/
abbrev Closes (m : Model) (loc : Location) (old via : Sparse.NumericTag)
    (child : CallId) (t s : Sparse.State) (framesT framesS : List Source.Frame) :=
  let t' := closed t child
  let s' := closed s child
  Entry.Scheduled.Step m.targetProgram t (Source.fill framesT (.endCall (.val [.callId child])))
    (asThread (Source.fill framesT (.val [.poison]))) t' ∧
  (∀ {next after}, Entry.Scheduled.Step m.targetProgram t (Source.fill framesT (.endCall (.val [.callId child])))
    next after → next = asThread (Source.fill framesT (.val [.poison])) ∧ after = t') ∧
  Entry.Scheduled.Step m.sourceProgram s (Source.fill framesS (.endCall (.val [.callId child])))
    (asThread (Source.fill framesS (.val [.poison]))) s' ∧
  Parent m t' s' ∧ Source.StateWF t' ∧
  (ChildOwners m loc old via child).erase child = m.owners ∧ Released child t' s'

/-- The initialized byte in the child reborrow, addressed by an actual numeric tag. -/
@[expose] def bytePlace (loc : Location) (tag : Sparse.NumericTag) : Sparse.Place :=
  ⟨loc, tag, 1⟩

/-- A related byte and a read-only access certificate. Neither side needs
write permission at this tag. -/
abbrev ByteRead (m : Model) (loc : Location) (tag : Sparse.NumericTag) (t s : Sparse.State) :=
  ∃ v w, m.scalarRel v w ∧ t.heap loc = some v ∧ s.heap loc = some w ∧
    t.blocks.read t.calls (bytePlace loc tag) = some t.blocks ∧
    s.blocks.read s.calls (bytePlace loc tag) = some s.blocks

/-- Paired copies of the certified byte with universal inversion of the target. -/
abbrev Copies (m : Model) (loc : Location) (tag : Sparse.NumericTag) (t s : Sparse.State)
    (framesT framesS : List Source.Frame) :=
  let copy : Source.Expr := .copy (.place (bytePlace loc tag))
  ∃ v w, m.scalarRel v w ∧
    Entry.Scheduled.Step m.targetProgram t (Source.fill framesT copy)
      (asThread (Source.fill framesT (.val [v]))) t ∧
    (∀ {next state}, Entry.Scheduled.Step m.targetProgram t (Source.fill framesT copy) next state →
      next = asThread (Source.fill framesT (.val [v])) ∧ state = t) ∧
    Entry.Scheduled.Step m.sourceProgram s (Source.fill framesS copy)
      (asThread (Source.fill framesS (.val [w]))) s

/-- A literal resumed read in the continuation of the explicit close. -/
@[expose] def closeThenCopy (child : CallId) (loc : Location) (tag : Sparse.NumericTag) : Source.Expr :=
  OpenCall.seq (.endCall (.val [.callId child])) (.copy (.place (bytePlace loc tag)))

abbrev ClosesAndCopies (m : Model) (loc : Location) (old via tag : Sparse.NumericTag)
    (child : CallId) (t s : Sparse.State) :=
  let input : Thread := .inl (closeThenCopy child loc tag)
  let afterT := closed t child
  let afterS := closed s child
  ∃ v w, m.scalarRel v w ∧
    Concurrent.LocalSteps (Entry.Scheduled.Step m.targetProgram) 3 input t (.inr (.val [v])) afterT ∧
    Concurrent.LocalSteps (Entry.Scheduled.Step m.sourceProgram) 3 input s (.inr (.val [w])) afterS ∧
    Parent m afterT afterS ∧ (ChildOwners m loc old via child).erase child = m.owners ∧
    Released child afterT afterS

/-- Only the initialized Reserved byte contributes an implicit read. -/
@[expose] def closePlan (loc : Location) : ProtectorEnd.EndPlan :=
  ⟨[loc.1], fun _ => [loc.2]⟩

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected
