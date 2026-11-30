module

public import Silmaril.X86.PureLeaf.Canonical.Defs
import Silmaril.X86.PureLeaf.Thms

public section

namespace Silmaril.Proofs.X86.PureLeaf.Canonical

open Silmaril.X86
open Silmaril.X86.PureLeaf
open Silmaril.X86.PureLeaf.Canonical

private structure Tracks (xs : Inputs) (sym : SymbolicState) (s : State) : Prop where
  regs : ∀ {r e}, sym.regs r = some e → e.eval xs = (s.read r).setWidth 32
  cmp : ∀ {l r}, sym.cmp = some (l, r) → s.flags = Ext.subFlagsN (l.eval xs) r

private theorem tracks_initial (args : List Arg) (s : State) :
    Tracks (inputs s) (.initial args) s := by
  constructor
  · intro r e h
    cases hr : args.find? (fun arg => decide (arg.reg = r)) with
    | none => simp [SymbolicState.initial, hr] at h
    | some arg =>
      have reg : arg.reg = r :=
        of_decide_eq_true (List.find?_some (p := fun (a : Arg) => decide (a.reg = r)) hr)
      have he : Expr.arg arg = e := by simpa [SymbolicState.initial, hr] using h
      subst e
      simp [Expr.eval, inputs, reg]
  · simp [SymbolicState.initial]

private theorem Tracks.write {xs : Inputs} {sym : SymbolicState} {s : State}
    (h : Tracks xs sym s) (r : Reg) (e : Expr) :
    Tracks xs (sym.write r e) (s.write r ((e.eval xs).setWidth 64)) := by
  constructor
  · intro q value hq
    by_cases eq : q = r
    · subst q
      simp [SymbolicState.write] at hq
      subst value
      simp
    · exact (h.regs (by simpa [SymbolicState.write, eq] using hq)).trans
        (by simp [eq])
  · exact h.cmp

private theorem eval_add (xs : Inputs) (e : Expr) (offset : BitVec 32) :
    (add e offset).eval xs = e.eval xs + offset := by
  by_cases h : offset = 0#32 <;> simp [add, h, Expr.eval]

private theorem step_sound {xs : Inputs} {sym next : SymbolicState} {s : State} {op : RegisterOp}
    (track : Tracks xs sym s) (h : normalizeStep sym op = .ok next) :
    Tracks xs next (op.eval s) := by
  cases op with
  | move32 dst value =>
    cases h
    exact track.write dst.reg (.literal value)
  | copy32 dst src =>
    cases hs : sym.regs src <;> simp [normalizeStep, SymbolicState.read, hs] at h
    rename_i value
    subst next
    simpa [RegisterOp.eval, track.regs hs] using track.write dst.reg value
  | zero32 dst =>
    cases h
    exact ⟨(track.write dst.reg (.literal 0)).regs, by simp⟩
  | leaArg offset =>
    cases hr : sym.regs .rdi <;> simp [normalizeStep, SymbolicState.read, hr] at h
    rename_i value
    subst next
    simpa [RegisterOp.eval, eval_add, track.regs hr] using track.write .rax (add value offset)
  | andMask mask =>
    cases hr : sym.regs .rax <;> simp [normalizeStep, SymbolicState.read, hr] at h
    rename_i value
    subst next
    refine ⟨?_, by simp⟩
    intro r e known
    have written := (track.write .rax (.andImm value (mask.signExtend 32))).regs known
    simpa only [RegisterOp.eval, Expr.eval, track.regs hr, State.read_mk_regs] using written
  | cmpImm8 src imm =>
    cases hr : sym.regs src <;> simp [normalizeStep, SymbolicState.read, hr] at h
    subst next
    exact ⟨track.regs, by
      intro l r hc
      cases hc
      simp [RegisterOp.eval, track.regs hr]⟩
  | selectGe32 dst src =>
    cases hc : sym.cmp with
    | none => simp [normalizeStep, hc] at h
    | some cmp =>
      obtain ⟨left, right⟩ := cmp
      cases hd : sym.regs dst.reg <;> cases hs : sym.regs src <;>
        simp [normalizeStep, SymbolicState.read, hc, hd, hs, Bind.bind, Except.bind] at h
      rename_i old value
      simp [Pure.pure, Except.pure] at h
      subst next
      have select : (.selectGe32 dst src : RegisterOp).eval s =
          s.write dst.reg (((Expr.ifSlt left right old value).eval xs).setWidth 64) := by
        simp only [RegisterOp.eval, track.cmp hc, Ext.eval_subFlagsN, Ext.Cond.afterCmp,
          Option.getD_some, Expr.eval, track.regs hd, track.regs hs]
        cases (left.eval xs).slt right <;> rfl
      rw [select]
      exact track.write dst.reg (.ifSlt left right old value)
  | _ => cases h

private theorem normalizeFrom_sound {xs : Inputs} {sym : SymbolicState} {s : State}
    {ops : List RegisterOp} {ir : Expr} (track : Tracks xs sym s)
    (h : normalizeFrom sym ops = .ok ir) :
    ((evalRegisterOps ops s).read .rax).setWidth 32 = ir.eval xs := by
  induction ops generalizing sym s with
  | nil =>
    cases hr : sym.regs .rax <;> simp [normalizeFrom, SymbolicState.read, hr] at h
    subst ir
    exact (track.regs hr).symm
  | cons op rest ih =>
    cases hs : normalizeStep sym op with
    | error e => simp [normalizeFrom, hs, Bind.bind, Except.bind] at h
    | ok next =>
      exact ih (step_sound track hs) (by simpa [normalizeFrom, hs, Bind.bind, Except.bind] using h)

private theorem op_frame (op : RegisterOp) (s : State) :
    (op.eval s).fsBase = s.fsBase ∧
    ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → (op.eval s).read r = s.read r := by
  constructor
  · cases op <;> rfl
  · intro r ha hc hd
    have scratch (dst : WriteReg32) : r ≠ dst.reg := by cases dst <;> assumption
    cases op <;> simp [RegisterOp.eval, Ext.writeByte, Ext.Sz.write, ha, scratch]

private theorem body_frame (ops : List RegisterOp) (s : State) :
    (evalRegisterOps ops s).fsBase = s.fsBase ∧
    ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → (evalRegisterOps ops s).read r = s.read r := by
  induction ops generalizing s with
  | nil => exact ⟨rfl, fun _ _ _ _ => rfl⟩
  | cons op rest ih =>
    obtain ⟨fs, gpr⟩ := ih (op.eval s)
    obtain ⟨fs', gpr'⟩ := op_frame op s
    exact ⟨fs.trans fs', fun r ha hc hd => (gpr r ha hc hd).trans (gpr' r ha hc hd)⟩

private theorem accepted {f : FunctionObject} {args : List Arg} {calls : List String}
    {body : Option (List RegisterOp)} {ir : Expr} (h : validate f args calls body = .ok ir) :
    ∃ ops, checkRegisters f ops = true ∧ normalize args ops = .ok ir := by
  unfold validate at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  cases decode : f.decode with
  | none => simp [decode] at h
  | some code =>
    simp only [decode] at h
    have accept {ops : List RegisterOp} (gate :
        (if checkRegisterOps false code ops then normalize args ops else .error .bodyMismatch) =
          .ok ir) : ∃ ops, checkRegisters f ops = true ∧ normalize args ops = .ok ir := by
      split at gate
      · rename_i checked
        exact ⟨ops, by simpa [checkRegisters, decode] using checked, gate⟩
      · cases gate
    cases body with
    | some ops => exact accept (ops := ops) h
    | none =>
      cases lowered : lowerCode code with
      | error => simp [lowered, Except.bind] at h
      | ok ops => exact accept (ops := ops) (by simpa [lowered, Except.bind] using h)

theorem normalize_sound {args : List Arg} {ops : List RegisterOp} {ir : Expr}
    (h : normalize args ops = .ok ir) (s : State) :
    ((evalRegisterOps ops s).read .rax).setWidth 32 = ir.eval (inputs s) :=
  normalizeFrom_sound (tracks_initial args s) h

theorem validate_relates {f : FunctionObject} {args : List Arg} {calls : List String}
    {body : Option (List RegisterOp)} {ir : Expr} (h : validate f args calls body = .ok ir) :
    ∃ code ops, Ext.decodeAll f.body.length f.body = some code ∧
      RegisterRelates false code ops ∧ normalize args ops = .ok ir := by
  obtain ⟨ops, checked, normalized⟩ := accepted h
  obtain ⟨code, decoded, relates⟩ := check_registers_relates checked
  exact ⟨code, ops, decoded, relates, normalized⟩

theorem validate_sound {f : FunctionObject} {args : List Arg} {calls : List String}
    {body : Option (List RegisterOp)} {ir : Expr} (h : validate f args calls body = .ok ir) :
    Correct f ir := by
  obtain ⟨ops, checked, normalized⟩ := accepted h
  constructor
  intro bias m exit mapped ready _
  have run := check_registers_sound checked mapped ready
  have value := normalize_sound normalized m.core
  obtain ⟨fs, gpr⟩ := body_frame ops m.core
  refine ⟨ops.length, _, run, ⟨rfl, fs, rfl, ?_, ?_⟩, ?_⟩
  · simp [finishRegisters]
  · intro r hr ha hc hd
    simpa [finishRegisters, hr] using gpr r ha hc hd
  · simpa [finishRegisters] using value

theorem refine {f : FunctionObject} {ir : Expr} {domain : Inputs → Prop} {spec : Inputs → BitVec 32}
    (run : Correct f ir) (agrees : AgreesOn domain ir spec) : CorrectOn f domain spec := by
  constructor
  intro bias m exit mapped ready inside
  obtain ⟨steps, final, trace, frame, value⟩ := run.run mapped ready trivial
  exact ⟨steps, final, trace, frame, value.trans (agrees _ inside)⟩

end Silmaril.Proofs.X86.PureLeaf.Canonical
