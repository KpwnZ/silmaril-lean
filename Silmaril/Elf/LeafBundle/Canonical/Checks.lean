module

public import Silmaril.Elf.LeafBundle.Canonical.Thms

/-! Two distinct SQLite 3.54.1 matrix bodies, with one downstream value proof.
The host replay can independently re-extract both receipts from the pinned ELFs. -/

@[expose] public section

namespace Silmaril.Elf.LeafBundle.Canonical.Checks

open Silmaril.X86.PureLeaf (FunctionObject RegisterOp)
open Silmaril.X86.PureLeaf.Canonical

inductive Profile where
  | gcc | clang

def artifact : Profile → Artifact
  | .gcc =>
    ⟨"matrix-3.54.1-gcc", "31d32767089dadc634fc6b07f5975fe8371a2c2d5765e35cea6fe0a82166ac06",
      .shared⟩
  | .clang =>
    ⟨"matrix-3.54.1-clang", "9b61e3043068618f03016f856ac61f3ff2a5ecbf029864e6ab38934bf1804d37",
      .shared⟩

def slice : Profile → Slice
  | .gcc =>
    ⟨⟨(artifact .gcc).sha256, 33, 1819, 12, 0x286a0, 0x286a0, 17⟩,
      [0x83, 0xfe, 0xff, 0xba, 0, 0, 0, 0, 0xb8, 25, 0, 0, 0, 0x0f, 0x4d, 0xc2, 0xc3],
      false⟩
  | .clang =>
    ⟨⟨(artifact .clang).sha256, 32, 1799, 12, 0x242e0, 0x242e0, 14⟩,
      [0x31, 0xc9, 0x83, 0xfe, 0xff, 0xb8, 25, 0, 0, 0, 0x0f, 0x4d, 0xc1, 0xc3],
      false⟩

def symbol : String := "sqlite3_setlk_timeout"

def row : RowDecl := ⟨⟨"sqlite.setlk-timeout", .registers, .sysv64, .returnSlot⟩, symbol⟩

def receipt (profile : Profile) : RowReceipt := ⟨row.declaration.symbol, symbol, some (slice profile)⟩

def timeoutIR : Expr := .ifSlt (.arg .second) 0xffffffff (.literal 25) (.literal 0)

/-- SQLite's i32 result with SETLK_TIMEOUT and API_ARMOR disabled. -/
def timeoutSpec (xs : Inputs) : BitVec 32 := if (xs .second).toInt < -1 then 25 else 0

theorem timeout_agrees : AgreesOn (fun _ => True) timeoutIR timeoutSpec := by
  intro xs _
  simp [timeoutIR, timeoutSpec, Expr.eval, BitVec.slt_eq_decide]

theorem accepted (profile : Profile) :
    validateReceipt (artifact profile) row (receipt profile) [.second] = .ok timeoutIR := by
  cases profile <;> rfl

/-- Each binary needs only its own receipt check to use the same IR theorem. -/
theorem timeout_returns (profile : Profile) :
    CorrectOn (slice profile).functionObject (fun _ => True) timeoutSpec :=
  Correct.refine (validateReceipt_sound (slice := slice profile) rfl (accepted profile))
    timeout_agrees

example : (slice .gcc).functionObject.decode ≠ (slice .clang).functionObject.decode := by
  decide +kernel

def clangBody : List RegisterOp :=
  [.zero32 .ecx, .cmpImm8 .rsi 255, .move32 .eax 25, .selectGe32 .eax .rcx]

example :
    validateReceipt (artifact .clang) row (receipt .clang) [.second] [] (some clangBody) =
      .ok timeoutIR := rfl

-- A valid proposal for one body must still match the instructions of the other.
example :
    validateReceipt (artifact .gcc) row (receipt .gcc) [.second] [] (some clangBody) =
      .error (.body .bodyMismatch) := rfl

private def clangWithByte (index : Nat) (value : X86.Byte) : RowReceipt :=
  { receipt .clang with
    slice := some { slice .clang with bytes := (slice .clang).bytes.set index value } }

/-- Corrupt the final RET with an incomplete two-byte opcode. -/
example :
    validateReceipt (artifact .clang) row (clangWithByte 13 0x0f) [.second] =
      .error (.body .decode) := rfl

-- A decodable mutation can instead change the canonical expression.
example :
    validateReceipt (artifact .clang) row (clangWithByte 6 24) [.second] ≠ .ok timeoutIR := by
  intro h
  cases h

example :
    validateReceipt (artifact .gcc) { row with declaration := { row.declaration with abi := .ms64 } }
      (receipt .gcc) [.second] = .error .abi := rfl

example :
    validateReceipt (artifact .gcc) row
      { receipt .gcc with slice := some { slice .gcc with extent :=
        { (slice .gcc).extent with size := 18 } } } [.second] =
      .error .extent := rfl

example :
    validateReceipt (artifact .gcc) row (receipt .gcc) [.first] =
      .error (.body (.unknownRegister .rsi)) := rfl

example :
    validateReceipt (artifact .gcc) row (receipt .gcc) [.second] ["callee"] =
      .error (.body .unsupportedCalls) := rfl

-- LEA of the unmodified argument and MOV of its low word share a result.
example :
    validate (⟨⟨0x1000, [0x8d, 0x07, 0xc3]⟩, 0, .sysv64, []⟩ : FunctionObject) [.first] =
      .ok (.arg .first) := rfl

example :
    validate (⟨⟨0x2000, [0x89, 0xf8, 0xc3]⟩, 0, .sysv64, []⟩ : FunctionObject) [.first] =
      .ok (.arg .first) := rfl

end Silmaril.Elf.LeafBundle.Canonical.Checks

#print axioms Silmaril.X86.PureLeaf.Canonical.validate_sound
#print axioms Silmaril.Elf.LeafBundle.Canonical.Checks.timeout_returns
