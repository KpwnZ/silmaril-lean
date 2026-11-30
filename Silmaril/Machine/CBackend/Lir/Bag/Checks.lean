module

import Silmaril.Machine.CBackend.Lir.Bag.Thms

namespace Silmaril.Machine.Lir.Bag.Checks

private def caller : Func Unit :=
  ⟨[], 0, [⟨[.call 1 [] [.reg ()]], .ret [.reg ()]⟩]⟩

private def provider : Func Unit :=
  ⟨[], 0, [⟨[.op (.const () 42)], .ret [.reg ()]⟩]⟩

private def inventory : Silmaril.Semantics.FunctionBag.Shape Unit Unit :=
  ⟨[⟨0, 0⟩], [], [], [], []⟩

private def bag : Bag Unit Unit :=
  Bag.ofInventory (shape := inventory) (Residual := Unit) ⟨fun _ => (0, caller), []⟩
    (fun _ => some 0)

private def link : Installation Unit := ⟨⟨[caller, provider]⟩, fun f => [f]⟩
private def watch : FuncId → Option Unit := fun f => if f = 1 then some () else none
private def memory : Memory := .ofList 0 []
private def start : State Unit := ⟨⟨0, 0, 0⟩, .empty, [], memory⟩
private def entered : State Unit := ⟨⟨1, 0, 0⟩, .empty, [⟨start.point, start.frame⟩], memory⟩
private def last : State Unit := { entered with point := ⟨1, 0, 1⟩, frame := Frame.empty.set () 42 }
private def resumed : State Unit := ⟨⟨0, 0, 1⟩, Frame.empty.set () 42, [], memory⟩
private theorem owned : bag.Owns 0 := ⟨caller, by simp [bag, Bag.ofInventory, inventory]⟩

/-- The concrete call executes a provider body, returns to its caller, and
records the provider receipt before the public return. -/
example : bag.Run link watch start [⟨(), 1, [], [42], memory, memory⟩] [42] memory := by
  refine .invoke (entry := entered) (last := last) (resume := resumed)
    owned rfl rfl rfl rfl rfl ?_ rfl rfl rfl ⟨rfl, rfl, rfl⟩ (.ret owned rfl)
  refine .single ⟨by decide, by decide, ?_, rfl⟩
  intro g args results fetched
  have bad : some (Code.instr (.op (.const () 42))) = some (Code.instr (.call g args results)) :=
    fetched
  cases bad

private def trap : Func Unit := ⟨[], 0, [⟨[], .trap⟩]⟩
private def trapBag : Bag Unit Unit := ⟨[(0, trap)], fun _ => some 0⟩
private def trapLink : Installation Unit := ⟨⟨[trap]⟩, fun f => [f]⟩

private theorem noReturn {calls values final} :
    ¬ trapBag.Run trapLink watch start calls values final := by
  intro run
  have trapped : Behaves trapLink.program start (.trapped memory) := ⟨start, .refl, rfl⟩
  cases Behaves.unique trapped run.behaves

/-- A universal claim about returning executions holds for the trapping
program. The method contract cannot be proved with that claim alone. -/
example : (∀ calls values final, trapBag.Run trapLink watch start calls values final → False) ∧
    ¬ trapBag.MethodContract trapLink watch 0 [] memory (fun _ _ _ => True) := by
  refine ⟨fun _ _ _ run => noReturn run, ?_⟩
  rintro ⟨entry, started, ⟨_, _, _, run⟩, _⟩
  have equal : some start = some entry := started
  cases equal
  exact noReturn run

end Silmaril.Machine.Lir.Bag.Checks
