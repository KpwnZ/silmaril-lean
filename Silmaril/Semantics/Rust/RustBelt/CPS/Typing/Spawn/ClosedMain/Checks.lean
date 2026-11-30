module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.ClosedMain.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Thms

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris.ProgramLogic ClosedSpawnJoin
open Operational (Location)

private theorem singleton_step (ctx : Context) {e out : Expr} {heap next : Heap}
    (step : HeadStep e heap out next []) :
    Language.ErasedStep ([ctx.fill e], heap) ([ctx.fill out], next) :=
  ⟨[], .atomic (iris_primStep_iff.mpr ⟨rfl, .fill ctx step⟩) [] []⟩

private theorem beta_one (self arg : Binder) (body : Expr)
    (closed : body.Closed (Binder.names [self, arg])) (v : Value) (heap : Heap) :
    HeadStep (.app (Value.recursive self [arg] body closed).toExpr [v.toExpr])
      heap (unaryBody self arg body v) heap [] :=
  .control (.beta (by simp [toValue_toExpr]) closed rfl)

/-- The entry reaches the spawn call after a real allocation and both
phases of the initializing store. The newly allocated cell holds 37. -/
theorem closed_spawn_join_main_prefix (l : Location) :
    ∃ heap : Heap,
      Reaches ([entry closedSpawnJoinMain], Heap.empty)
        ([spawnCall (.lit (.loc l)) exitCont.toExpr], heap) ∧
      heap l = some ⟨.rst 0, .lit (.int 37)⟩ := by
  let envBody := initializeEnv (.var "env") exitCont.toExpr
  let env : Value := .recursive .anon [.named "env"] envBody rfl
  let allocate : Context := [ContextItem.appR env [] []]
  let branches : List Expr := [.alloc (.lit (.int 1)), .lit (.loc ⟨41, 1337⟩)]
  let box : Value := .lit (.loc l)
  let heap := Heap.empty.initMem l 1
  let locked := heap.set l ⟨.wst, .lit .poison⟩
  let stored := locked.set l ⟨.rst 0, .lit (.int 37)⟩
  let tail := spawnCall box.toExpr exitCont.toExpr
  let resume : Value := .recursive .anon [.anon] tail rfl
  let write : Context := [ContextItem.appR resume [] []]
  have enter : Reaches ([entry closedSpawnJoinMain], Heap.empty)
      ([allocate.fill (newExpr 1)], Heap.empty) :=
    .single (singleton_step [] (beta_one .anon (.named "return")
      (spawnJoinMainBody (.var "return")) rfl exitCont Heap.empty))
  have startNew : Language.ErasedStep ([allocate.fill (newExpr 1)], Heap.empty)
      ([allocate.fill (.case (.binOp .le (.lit (.int 1)) (.lit (.int 0))) branches)], Heap.empty) := by
    apply singleton_step allocate
    exact .control (.beta (by decide) rfl rfl)
  have positive : Language.ErasedStep
      ([allocate.fill (.case (.binOp .le (.lit (.int 1)) (.lit (.int 0))) branches)], Heap.empty)
      ([allocate.fill (.case (.lit (.int 0)) branches)], Heap.empty) :=
    singleton_step (.case branches :: allocate) (.binOp (.le 1 0))
  have choose : Language.ErasedStep ([allocate.fill (.case (.lit (.int 0)) branches)], Heap.empty)
      ([allocate.fill (.alloc (.lit (.int 1)))], Heap.empty) :=
    singleton_step allocate (.control (.case (by decide) rfl))
  have allocateCell : Language.ErasedStep ([allocate.fill (.alloc (.lit (.int 1)))], Heap.empty)
      ([allocate.fill box.toExpr], heap) :=
    singleton_step allocate (.alloc (by decide) (fun _ => rfl))
  have bindEnv : Language.ErasedStep ([allocate.fill box.toExpr], heap)
      ([write.fill (.write .na1 box.toExpr (.lit (.int 37)))], heap) :=
    singleton_step [] (beta_one .anon (.named "env") envBody rfl box heap)
  have before : heap l = some ⟨.rst 0, .lit .poison⟩ := by
    simp [heap, Heap.initMem, Operational.InRange]
  have lockCell : Language.ErasedStep ([write.fill (.write .na1 box.toExpr (.lit (.int 37)))], heap)
      ([write.fill (.write .na2 box.toExpr (.lit (.int 37)))], locked) :=
    singleton_step write (.writeNa1 rfl before)
  have fillCell : Language.ErasedStep ([write.fill (.write .na2 box.toExpr (.lit (.int 37)))], locked)
      ([write.fill (.lit .poison)], stored) :=
    singleton_step write (.writeNa2 (old := .lit .poison) rfl (by simp [locked, Heap.set]))
  have resumeSpawn : Language.ErasedStep ([write.fill (.lit .poison)], stored) ([tail], stored) :=
    singleton_step [] (beta_one .anon .anon tail rfl (.lit .poison) stored)
  exact ⟨stored, (((((((enter.tail startNew).tail positive).tail choose).tail allocateCell).tail
    bindEnv).tail lockCell).tail fillCell).tail resumeSpawn, by simp [stored, Heap.set]⟩

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
