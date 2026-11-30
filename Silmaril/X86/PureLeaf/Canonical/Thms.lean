module

public import Silmaril.X86.PureLeaf.Canonical.Defs
import Silmaril.Proofs.X86.PureLeaf.Canonical.Sound

public section

namespace Silmaril.X86.PureLeaf.Canonical

/-- Successful normalization preserves the low return word in the
existing register IR for every incoming machine state. -/
theorem normalize_sound {args : List Arg} {ops : List RegisterOp} {ir : Expr}
    (h : normalize args ops = .ok ir) (s : State) :
    ((evalRegisterOps ops s).read .rax).setWidth 32 = ir.eval (inputs s) :=
  Proofs.X86.PureLeaf.Canonical.normalize_sound h s

/-- The byte gate consumes the full decode and relates it to the register
body before projecting to the canonical expression. -/
theorem validate_relates {f : FunctionObject} {args : List Arg} {calls : List String}
    {body : Option (List RegisterOp)} {ir : Expr} (h : validate f args calls body = .ok ir) :
    ∃ code ops, Ext.decodeAll f.body.length f.body = some code ∧
      RegisterRelates false code ops ∧ normalize args ops = .ok ir :=
  Proofs.X86.PureLeaf.Canonical.validate_relates h

/-- Accepted concrete bytes have a finite first return with the canonical
IR value and SysV frame, at every placement satisfying the entry premises. -/
theorem validate_sound {f : FunctionObject} {args : List Arg} {calls : List String}
    {body : Option (List RegisterOp)} {ir : Expr} (h : validate f args calls body = .ok ir) :
    Correct f ir :=
  Proofs.X86.PureLeaf.Canonical.validate_sound h

/-- Apply a separately proved value specification on the client's input domain. -/
theorem Correct.refine {f : FunctionObject} {ir : Expr} {domain : Inputs → Prop}
    {spec : Inputs → BitVec 32} (run : Correct f ir) (agrees : AgreesOn domain ir spec) :
    CorrectOn f domain spec :=
  Proofs.X86.PureLeaf.Canonical.refine run agrees

end Silmaril.X86.PureLeaf.Canonical
