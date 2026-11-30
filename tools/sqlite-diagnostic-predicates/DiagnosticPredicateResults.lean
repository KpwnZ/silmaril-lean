module

public import Silmaril.Elf.Corpus.SqliteDiagnosticPredicates.Thms
public import Silmaril.Elf.Corpus.SqliteDiagnosticB.Thms
public import Silmaril.Compiler.C.PureSpec.Sqlite.DiagnosticPredicates.Thms
import Silmaril.X86.Ext9.Thms
import Init.Omega

@[expose] public section

namespace DiagnosticPredicateResults

open Silmaril.Elf.Corpus.SqliteDiagnosticPredicates
open Silmaril.Elf.Corpus.SqliteDiagnosticB (Correct)
open Silmaril.Compiler.C.PureSpec.Sqlite.DiagnosticPredicates
open Silmaril.X86.PureLeaf (FunctionObject)
open Silmaril.X86.PureLeaf.Listing (check)

example : check { fatalGccObject with abi := .ms64 } fatalGccCode = false := by decide
example : check { fatalClangObject with relocationOffsets := [0] } fatalClangCode = false :=
  by decide
example : check allowedGccObject allowedClangCode = false := by decide
example : check fatalGccObject
    ({ fatalGccCode[0] with instruction := Instructions.leaEax 0xfffffffa#32 } ::
      fatalGccCode.drop 1) = false := by decide
example : check maskGccObject maskClangCode = false := by decide
example : check { maskGccSlice with bytes := maskGccSlice.bytes.set 13 0xd1 }.functionObject
    maskGccCode = false := by decide
example : check { maskClangSlice with bytes := maskClangSlice.bytes.set 5 0x41 }.functionObject
    maskClangCode = false := by decide
example : check { clzGccSlice with bytes := clzGccSlice.bytes.set 2 0xbc }.functionObject
    clzCode = false := by decide
example : check { clzClangSlice with bytes := clzClangSlice.bytes.set 6 0x3e }.functionObject
    clzCode = false := by decide
example : clzGccSlice.check clangArtifact = false := by decide
example : clzClangSlice.check gccArtifact = false := by decide

/-- Observe the two generated signed C results in EAX. -/
def fatalResult (x : BitVec 32) : BitVec 32 :=
  BitVec.ofInt 32 (isFatalErrorContract.result [x.toInt])

def allowedResult (x : BitVec 32) : BitVec 32 :=
  BitVec.ofInt 32 (allowedOpContract.result [x.toInt])

def maskResult (x : BitVec 32) : BitVec 16 :=
  BitVec.ofInt 16 (operatorMaskContract.result [x.toInt])

private theorem testEq (x y : BitVec 32) : (x == y) = decide (x.toInt = y.toInt) := by
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.toInt_inj]

theorem fatalEval_sound (x : BitVec 32) : fatalEval x = fatalResult x := by
  simp only [fatalEval, fatalResult, isFatalErrorContract, isFatalError, testEq]
  change (if decide (x.toInt = 0) || decide (x.toInt = 5) || decide (x.toInt = 6)
    then 0#32 else 1#32) = BitVec.ofInt 32
      (if (x.toInt ≠ 0 ∧ x.toInt ≠ 5) ∧ x.toInt ≠ 6 then 1 else 0)
  by_cases h0 : x.toInt = 0 <;> by_cases h5 : x.toInt = 5 <;>
    by_cases h6 : x.toInt = 6 <;> simp [h0, h5, h6]

theorem allowedEval_sound (x : BitVec 32) : allowedEval x = allowedResult x := by
  simp only [allowedEval, allowedResult, allowedOpContract, allowedOp, testEq, BitVec.sle_eq_decide]
  change (if decide (x.toInt ≤ 58) &&
    (decide (54 ≤ x.toInt) || decide (x.toInt = 50) ||
      decide (x.toInt = 51) || decide (x.toInt = 45)) then 1#32 else 0#32) =
      BitVec.ofInt 32 (if 58 < x.toInt then 0 else if 54 ≤ x.toInt then 1
        else if (x.toInt = 50 ∨ x.toInt = 51) ∨ x.toInt = 45 then 1 else 0)
  by_cases hi : x.toInt ≤ 58
  · have hn : ¬ 58 < x.toInt := by omega
    by_cases mid : 54 ≤ x.toInt
    · simp [hi, hn, mid]
    · simp [hi, hn, mid, Bool.or_eq_true]
      split <;> rfl
  · have hp : 58 < x.toInt := by omega
    simp [hi, hp]

private theorem inputInRange (x : BitVec 32) :
    Silmaril.Compiler.C.PureSpec.Scalar.i32.inRange x.toInt = true := by
  change decide (-2147483648 ≤ x.toInt ∧ x.toInt < 2147483648) = true
  exact decide_eq_true ⟨BitVec.le_toInt x, BitVec.toInt_lt⟩

theorem maskDomain_iff (x : BitVec 32) :
    maskDomain x ↔ operatorMaskContract.domain [x.toInt] := by
  change maskDomain x ↔
    (Silmaril.Compiler.C.PureSpec.Scalar.i32.inRange x.toInt = true ∧ True) ∧ allowedOp x.toInt = 1
  simp only [inputInRange, true_and, mask_tokens, maskDomain, List.mem_cons, List.not_mem_nil,
    or_false, ← BitVec.toInt_inj]
  rfl

theorem maskEval_sound (x : BitVec 32) (admit : maskDomain x) : maskEval x = maskResult x := by
  simp only [maskDomain, List.mem_cons, List.not_mem_nil, or_false] at admit
  rcases admit with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl

example : ¬ operatorMaskContract.domain [59] := by
  intro h
  exact (by decide : (0 : Int) ≠ 1) h.2

example : operatorMaskBody.run [86] = .error (.undefined "shift count out of range") := rfl
example : operatorMaskBody.run [84] = .error (.undefined "signed integer overflow") := rfl
example : operatorMaskBody.run [69] = .ok 0 := rfl

theorem fatalSource (x : BitVec 32) :
    (isFatalErrorBody.run [x.toInt]).map (BitVec.ofInt 32) = .ok (fatalResult x) :=
  congrArg (Except.map (BitVec.ofInt 32))
    (fatal_checked.evaluates [x.toInt] ⟨inputInRange x, trivial⟩)

theorem allowedSource (x : BitVec 32) :
    (allowedOpBody.run [x.toInt]).map (BitVec.ofInt 32) = .ok (allowedResult x) :=
  congrArg (Except.map (BitVec.ofInt 32))
    (allowed_checked.evaluates [x.toInt] ⟨inputInRange x, trivial⟩)

theorem maskSource (x : BitVec 32) (admit : maskDomain x) :
    (operatorMaskBody.run [x.toInt]).map (BitVec.ofInt 16) = .ok (maskResult x) :=
  congrArg (Except.map (BitVec.ofInt 16))
    (mask_checked.evaluates [x.toInt] ((maskDomain_iff x).mp admit))

theorem fatalGcc : Correct fatalGccObject (fun _ => True) fatalResult 8 :=
  fatalGcc_validates.of_eval (domain := fun _ => True) (fun x _ => fatalEval_sound x)

theorem fatalClang : Correct fatalClangObject (fun _ => True) fatalResult 9 :=
  fatalClang_validates.of_eval (domain := fun _ => True) (fun x _ => fatalEval_sound x)

theorem allowedGcc : Correct allowedGccObject (fun _ => True) allowedResult 14 :=
  allowedGcc_validates.of_eval (domain := fun _ => True) (fun x _ => allowedEval_sound x)

theorem allowedClang : Correct allowedClangObject (fun _ => True) allowedResult 15 :=
  allowedClang_validates.of_eval (domain := fun _ => True) (fun x _ => allowedEval_sound x)

private theorem mask_agrees {f : FunctionObject} {scratch : List Silmaril.X86.Reg} {bound : Nat}
    (proof : MaskCorrect f scratch maskEval bound) : MaskCorrect f scratch maskResult bound := by
  intro bias m exit mapped call admit
  obtain ⟨steps, s, finite, frame, value, trace⟩ := proof mapped call admit
  exact ⟨steps, s, finite, frame, value.trans (maskEval_sound _ admit), trace⟩

theorem maskGcc : MaskCorrect maskGccObject [.rax, .rcx, .rdx] maskResult 10 :=
  mask_agrees maskGcc_validates

theorem maskClang : MaskCorrect maskClangObject [.rax, .rcx, .rdi] maskResult 11 :=
  mask_agrees maskClang_validates

/-- Observe the generated signed `int` in EAX over the nonzero RDI domain. -/
def clzResult (x : BitVec 64) (_ : x ≠ 0#64) : BitVec 32 :=
  BitVec.ofInt 32 (countLeadingZerosContract.result [Int.ofNat x.toNat])

theorem clzDomain_iff (x : BitVec 64) :
    x ≠ 0#64 ↔ countLeadingZerosContract.domain [Int.ofNat x.toNat] := by
  have fits : Silmaril.Compiler.C.PureSpec.Scalar.u64.inRange (x.toNat : Int) = true := by
    change decide (0 ≤ (x.toNat : Int) ∧ (x.toNat : Int) < 18446744073709551616) = true
    exact decide_eq_true ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr x.isLt⟩
  change x ≠ 0#64 ↔ (Silmaril.Compiler.C.PureSpec.Scalar.u64.inRange (x.toNat : Int) = true ∧
    True) ∧ (x.toNat : Int) ≠ 0
  simp only [fits, true_and, Int.ofNat_ne_zero, ne_eq, ← BitVec.toNat_inj,
    BitVec.toNat_ofNat, Nat.zero_mod]

private theorem xor63 (index : Nat) (fits : index < 64) :
    BitVec.ofNat 32 index ^^^ 63#32 = BitVec.ofNat 32 (63 - index) := by
  let low := BitVec.ofNat 6 index
  have widened : low.setWidth 32 = BitVec.ofNat 32 index :=
    BitVec.setWidth_ofNat_of_le_of_lt (by decide) fits
  rw [← widened]
  change low.setWidth 32 ^^^ (BitVec.allOnes 6).setWidth 32 = BitVec.ofNat 32 (63 - index)
  rw [← BitVec.setWidth_xor, BitVec.xor_allOnes]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_not,
    show low.toNat = index from Nat.mod_eq_of_lt fits, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]

theorem clzEval_sound (x : BitVec 64) (nonzero : x ≠ 0#64) :
    clzEval x nonzero = clzResult x nonzero := by
  have positive : x.toNat ≠ 0 := by simpa [← BitVec.toNat_inj] using nonzero
  have fits : Nat.log2 x.toNat < 64 := (Nat.log2_lt positive).mpr x.isLt
  change BitVec.ofNat 32 (Silmaril.X86.Ext9.bsrIndex x) ^^^ 63#32 =
    BitVec.ofNat 32 (63 - Nat.log2 x.toNat)
  rw [Silmaril.X86.Ext9.bsrIndex_eq_log2 x nonzero]
  exact xor63 _ fits

theorem clzSource (x : BitVec 64) (nonzero : x ≠ 0#64) :
    (countLeadingZerosBody.run [Int.ofNat x.toNat]).map (BitVec.ofInt 32) = .ok (clzResult x nonzero) :=
  congrArg (Except.map (BitVec.ofInt 32))
    (clz_checked.evaluates [Int.ofNat x.toNat] ((clzDomain_iff x).mp nonzero))

example : ¬ countLeadingZerosContract.domain [0] := by
  intro admit
  exact admit.2 rfl

example : countLeadingZerosBody.run [0] = .error (.undefined "__builtin_clzll on zero") := rfl
example : countLeadingZerosBody.run [1] = .ok 63 := rfl
example : countLeadingZerosBody.run [2^63] = .ok 0 := rfl

open Silmaril.X86 in
example (s : State) (mem : Silmaril.Process.Memory) (zero : s.read .rdi = 0#64) :
    Ext9.exec Instructions.bsrRdi s mem 4 = .undefinedCondition .e := by
  simp [Ext9.exec, Ext9.execNew, Ext.readRM, Ext.Sz.read, zero]

private theorem clz_agrees {f : FunctionObject} (proof : ClzCorrect f clzEval) :
    ClzCorrect f clzResult := by
  intro bias m exit mapped call nonzero
  obtain ⟨s, frame, value, trace⟩ := proof mapped call nonzero
  exact ⟨s, frame, value.trans (clzEval_sound _ nonzero), trace⟩

theorem clzGcc : ClzCorrect clzGccObject clzResult := clz_agrees clzGcc_validates

theorem clzClang : ClzCorrect clzClangObject clzResult := clz_agrees clzClang_validates

end DiagnosticPredicateResults

#print axioms Silmaril.Elf.Corpus.SqliteDiagnosticPredicates.fatalGcc_syntax
#print axioms Silmaril.Elf.Corpus.SqliteDiagnosticPredicates.fatalClang_syntax
#print axioms Silmaril.Elf.Corpus.SqliteDiagnosticPredicates.allowedGcc_syntax
#print axioms Silmaril.Elf.Corpus.SqliteDiagnosticPredicates.allowedClang_syntax
#print axioms Silmaril.Elf.Corpus.SqliteDiagnosticPredicates.fatalGcc_validates
#print axioms Silmaril.Elf.Corpus.SqliteDiagnosticPredicates.fatalClang_validates
#print axioms Silmaril.Elf.Corpus.SqliteDiagnosticPredicates.allowedGcc_validates
#print axioms Silmaril.Elf.Corpus.SqliteDiagnosticPredicates.allowedClang_validates
#print axioms Silmaril.Compiler.C.PureSpec.Sqlite.DiagnosticPredicates.fatal_checked
#print axioms Silmaril.Compiler.C.PureSpec.Sqlite.DiagnosticPredicates.allowed_checked
#print axioms DiagnosticPredicateResults.fatalSource
#print axioms DiagnosticPredicateResults.allowedSource
#print axioms DiagnosticPredicateResults.fatalEval_sound
#print axioms DiagnosticPredicateResults.allowedEval_sound
#print axioms DiagnosticPredicateResults.fatalGcc
#print axioms DiagnosticPredicateResults.fatalClang
#print axioms DiagnosticPredicateResults.allowedGcc
#print axioms DiagnosticPredicateResults.allowedClang
#print axioms Silmaril.Elf.Corpus.SqliteDiagnosticPredicates.maskGcc_syntax
#print axioms Silmaril.Elf.Corpus.SqliteDiagnosticPredicates.maskClang_syntax
#print axioms Silmaril.Elf.Corpus.SqliteDiagnosticPredicates.maskGcc_validates
#print axioms Silmaril.Elf.Corpus.SqliteDiagnosticPredicates.maskClang_validates
#print axioms Silmaril.Compiler.C.PureSpec.Sqlite.DiagnosticPredicates.mask_checked
#print axioms DiagnosticPredicateResults.maskDomain_iff
#print axioms DiagnosticPredicateResults.maskSource
#print axioms DiagnosticPredicateResults.maskEval_sound
#print axioms DiagnosticPredicateResults.maskGcc
#print axioms DiagnosticPredicateResults.maskClang
#print axioms Silmaril.Elf.Corpus.SqliteDiagnosticPredicates.clzGcc_syntax
#print axioms Silmaril.Elf.Corpus.SqliteDiagnosticPredicates.clzClang_syntax
#print axioms Silmaril.Elf.Corpus.SqliteDiagnosticPredicates.clzGcc_validates
#print axioms Silmaril.Elf.Corpus.SqliteDiagnosticPredicates.clzClang_validates
#print axioms Silmaril.Compiler.C.PureSpec.Sqlite.DiagnosticPredicates.clz_checked
#print axioms DiagnosticPredicateResults.clzDomain_iff
#print axioms DiagnosticPredicateResults.clzSource
#print axioms DiagnosticPredicateResults.clzEval_sound
#print axioms DiagnosticPredicateResults.clzGcc
#print axioms DiagnosticPredicateResults.clzClang
