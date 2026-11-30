module

public import Silmaril.Machine.CBackend.Lir.Bag.Defs

@[expose] public section
namespace Silmaril.Machine.Lir.Bag.Proofs

variable {Method R Hook : Type} [DecidableEq R]
variable {bag : Bag Method R} {link : Installation R} {watch : FuncId → Option Hook}

theorem behaves {start calls values mem} (run : bag.Run link watch start calls values mem) :
    Behaves link.program start (.returned values mem) := by
  induction run with
  | ret _ h => exact ⟨_, .refl, h⟩
  | next _ step _ _ ih =>
    obtain ⟨_, path, halt⟩ := ih
    exact ⟨_, .head step path, halt⟩
  | invoke _ _ _ _ enters _ body _ _ returns _ _ ih =>
    obtain ⟨_, path, halt⟩ := ih
    have provider : Steps link.program _ _ := Relation.ReflTransGen.mono (fun _ _ step => step.2.2.2) _ _ body
    exact ⟨_, .head enters (provider.trans (.head returns path)), halt⟩

end Silmaril.Machine.Lir.Bag.Proofs
