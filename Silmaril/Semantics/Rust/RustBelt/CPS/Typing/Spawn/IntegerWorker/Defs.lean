module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.TypedSpawn.Defs

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.Std Lifetime Packed Shared

variable {GF : BundledGFunctors} [TypeG GF]

@[expose] noncomputable def spawnInteger : PackedType GF :=
  let layout : FracturedCopyLayout GF :=
    ⟨1, integerOwnership, integer_ownership_has_size, integerOwnership_persistent⟩
  packPointee (copyLayoutSharing layout) 1 layout.own_size

@[expose] def spawnIntegerWf : TyWf (spawnInteger (GF := GF)) := ⟨[], []⟩
theorem spawn_integer_send : Send (spawnInteger (GF := GF)) := fun _ _ _ => .rfl
@[expose] def intOnceBody : Expr := .app (.var "return") [.var "env"]

@[expose] def intCallOnce : Value := .recursive .anon [.named "return", .named "env"] intOnceBody rfl

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
