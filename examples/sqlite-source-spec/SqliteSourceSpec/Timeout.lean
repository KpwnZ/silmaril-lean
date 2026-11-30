module

public import Silmaril.Compiler.C.PureSpec.Sqlite.Timeout.Thms
public import Silmaril.Elf.LeafBundle.Canonical.Checks

/-! Use the generated C contract as the downstream result of both exact
canonical receipts. `db` is supplied as an admitted initialized C value. -/

@[expose] public section

namespace SqliteSourceSpec.Timeout

open Silmaril.Compiler.C.PureSpec.Sqlite.Timeout
open Silmaril.Elf.LeafBundle.Canonical (validateReceipt_sound)
open Silmaril.Elf.LeafBundle.Canonical.Checks (Profile accepted slice timeoutIR)
open Silmaril.X86 (MState Word)
open Silmaril.X86.PureLeaf (CallReady EntryMapped FirstReturn)
open Silmaril.X86.PureLeaf.Canonical

/-- Low RSI supplies the C int. The projected value is independent of RDI
and of the low RDX word carrying flags. -/
def wordSpec (xs : Inputs) : BitVec 32 :=
  BitVec.ofInt 32 (sqlite3_setlk_timeout (xs .second).toInt)

theorem canonical_agrees : AgreesOn (fun _ => True) timeoutIR wordSpec := by
  intro xs _
  by_cases below : (xs .second).toInt < -1 <;>
    simp [timeoutIR, wordSpec, Expr.eval, BitVec.slt_eq_decide, sqlite3_setlk_timeout, below]

/-- Each compiler supplies its own exact receipt acceptance to the same proof. -/
theorem returns_generated (profile : Profile) :
    CorrectOn (slice profile).functionObject (fun _ => True) wordSpec :=
  Correct.refine (validateReceipt_sound (slice := slice profile) rfl (accepted profile))
    canonical_agrees

/-- Compose the exact binary run with the checked C body and the generated
contract. The frame and return-slot observation come from the canonical API. -/
theorem returns_with_source {Pointer : Type} (profile : Profile) {bias : Nat}
    {before : MState} {exit : Word} (db : Pointer)
    (mapped : EntryMapped (slice profile).functionObject bias before)
    (ready : CallReady before exit) :
    let xs := inputs before.core
    let args := arguments db (xs .second) (xs .third)
    ∃ steps after value,
      FirstReturn exit (before.core.read .rsp).toNat steps before after ∧
      Frame before exit after ∧
      (after.core.read .rax).setWidth 32 = BitVec.ofInt 32 value ∧
      sqlite3_setlk_timeoutContract.denotes args before.memory value after.memory ∧
      sqlite3_setlk_timeoutBody.denotes args before.memory value after.memory := by
  obtain ⟨steps, after, ret, frame, value⟩ := (returns_generated profile).run mapped ready trivial
  let args := arguments db ((inputs before.core) .second) ((inputs before.core) .third)
  have denotes : sqlite3_setlk_timeoutContract.denotes args before.memory
      (sqlite3_setlk_timeoutContract.result args) after.memory := ⟨rfl, frame.memory⟩
  exact ⟨steps, after, sqlite3_setlk_timeoutContract.result args, ret, frame, value, denotes,
    (denotes_iff args before.memory after.memory _).mpr denotes⟩

example : sqlite3_setlk_timeout (-2147483648) = 25 := rfl
example : sqlite3_setlk_timeout (-2) = 25 := rfl
example : sqlite3_setlk_timeout (-1) = 0 := rfl
example : sqlite3_setlk_timeout 0 = 0 := rfl
example : sqlite3_setlk_timeout 2147483647 = 0 := rfl

end SqliteSourceSpec.Timeout
