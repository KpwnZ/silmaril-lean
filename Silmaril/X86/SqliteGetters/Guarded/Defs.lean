module

public import Silmaril.X86.SqliteGetters.Defs
public import Silmaril.X86.Open9.Defs

/-! # Bounded read-only getter paths

A path lists instruction slices in execution order. A branch can skip a slice,
but evaluation must establish the actual next RIP before executing it.
-/

@[expose] public section

namespace Silmaril.X86.SqliteGetters.Guarded

open MemEvent (Event ext9Accesses)

abbrev Instr := Ext9.Instr

def base (i : Ext.Instr) : Instr := .ext8 (.base i)

def ret : Instr := base .ret

structure Line where
  offset : Nat
  size : Nat
  instr : Instr

abbrev Path := List Line

/-- Field read budget for the load, extension, TEST and CMP forms in these
recipes. The machine theorem also states the actual trace and its bound. -/
def Line.fieldRead (line : Line) : Bool := match line.instr with
  | .ext8 (.base (.load ..))
  | .ext8 (.base (.movx _ _ _ _ (.mem _)))
  | .ext8 (.base (.testI8 (.mem _) _))
  | .ext8 (.base (.cmpI8 (.mem _) _)) => true
  | _ => false

def Line.check (line : Line) (body : Body) : Bool :=
  decide (line.offset + line.size ≤ body.bytes.length) &&
    decide (Open9.decode ((body.bytes.drop line.offset).take line.size) =
      some (line.instr, line.size))

def Path.check (path : Path) (maxReads : Nat) (body : Body) : Bool :=
  decide ((path.filter Line.fieldRead).length ≤ maxReads) &&
    path.all (fun line => line.check body)

open Classical in
/-- The evaluator ends at the first plain RET and checks each actual successor.
It uses the existing instruction semantics and architectural access function.
Every executed instruction must preserve memory. -/
noncomputable def Path.eval (anchor : Word) (m : MState) : Path → Option (MState × List Event)
  | [] => none
  | line :: tail =>
    if m.core.rip = atBias anchor line.offset then
      match Ext9.exec line.instr m.core m.memory line.size with
      | .ok core memory =>
        if memory = m.memory then
          let mid : MState := ⟨core, m.memory⟩
          let trace := ext9Accesses line.instr m.core line.size
          if line.instr = ret then
            if tail.isEmpty then some (mid, trace) else none
          else
            (Path.eval anchor mid tail).map fun (final, later) => (final, trace ++ later)
        else none
      | _ => none
    else none

/-- A finite Open9 execution with exact architectural data events, ending
with a plain RET. The count includes that final instruction. -/
inductive Returns (body : Body) (anchor : Word) : Nat → MState → MState → List Event → Prop
  | last {m t : MState} {line : Line}
      (pc : m.core.rip = atBias anchor line.offset)
      (checked : line.check body = true)
      (plainRet : line.instr = ret)
      (step : Open9.step m = some t) :
      Returns body anchor 1 m t (ext9Accesses line.instr m.core line.size)
  | next {n : Nat} {m mid t : MState} {line : Line} {later : List Event}
      (pc : m.core.rip = atBias anchor line.offset)
      (checked : line.check body = true)
      (ordinary : line.instr ≠ ret)
      (step : Open9.step m = some mid)
      (tail : Returns body anchor n mid t later) :
      Returns body anchor (n + 1) m t (ext9Accesses line.instr m.core line.size ++ later)

/-- The observable result of the getter. The return slot is included in the
access count. Flags and RCX are caller-saved, and only the Clang nochange body
uses RCX. The other modeled registers, FS base and the whole memory are framed. -/
def Observes (body : Body) (bias : Word) (m : MState) (exit value : Word) (accesses : List Event)
    (maxReads maxSteps : Nat) (clobbersRCX : Bool := false) : Prop :=
  ∃ n flags rcx,
    n ≤ maxSteps ∧ accesses.length ≤ maxReads + 1 ∧
      let entry : MState := if clobbersRCX then { m with core := m.core.write .rcx rcx } else m
      Returns body (atBias bias body.address) n m (Final entry exit value flags) accesses

/-- Retain the absolute byte address and width of each architectural field read. -/
def fieldRead (m : MState) (offset width : Nat) : Event :=
  ⟨.load, (m.core.read .rdi).toNat + offset, width, false⟩

end Silmaril.X86.SqliteGetters.Guarded
