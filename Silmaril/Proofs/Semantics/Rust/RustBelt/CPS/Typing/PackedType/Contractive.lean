module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed

open Silmaril.Semantics.Rust.RustBelt
open Silmaril.Semantics.Rust.RustBelt.CPS
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared
open Iris Iris.Std Iris.BI Iris.OFE Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

theorem dist_typeDist2 {n : Nat} {a b : PackedType GF} (h : a ≡{n}≡ b) :
    typeDist2 n a b :=
  ⟨size_dist h, fun tid vs => ((own_ne tid vs).ne h).distLater,
    fun κ tid l => (shared_ne κ tid l).ne h⟩

theorem typeDist2_distLater {n : Nat} {a b : PackedType GF} (h : typeDist2 n a b) :
    DistLater n a b := by
  obtain ⟨hsize, hown, hshared⟩ := h
  intro m hm
  change type_unpack a ≡{m}≡ type_unpack b
  exact ⟨⟨(congrArg DiscreteO.mk hsize).dist, fun tid vs => hown tid vs m hm⟩,
    fun κ tid l => (hshared κ tid l).le (Nat.le_of_lt hm)⟩

theorem distLater_typeDist2Later {n : Nat} {a b : PackedType GF} (h : DistLater n a b) :
    typeDist2Later n a b := by
  cases n with
  | zero => trivial
  | succ n => exact dist_typeDist2 (h n (Nat.lt_succ_self n))

theorem type_contractive_type_ne {T : PackedType GF → PackedType GF} (h : TypeContractive T) :
    TypeNonExpansive T := by
  intro n a b hd
  exact dist_typeDist2 (typeDist2_distLater (h (n + 1) hd) n (Nat.lt_succ_self n))

theorem type_contractive_ne {T : PackedType GF → PackedType GF} (h : TypeContractive T) :
    NonExpansive T := by
  constructor
  intro n a b hd
  exact typeDist2_distLater (h (n + 1) (dist_typeDist2 hd)) n (Nat.lt_succ_self n)

/-- The source uses two applications for the Banach contraction
(`fixpoint.v:12–16`). -/
theorem type_2_contractive {T : PackedType GF → PackedType GF} (h : TypeContractive T) :
    Contractive (Nat.repeat T 2) := by
  constructor
  intro n a b hd
  have first := h n (distLater_typeDist2Later hd)
  exact typeDist2_distLater (h (n + 1) first) n (Nat.lt_succ_self n)

omit G in
private theorem shrOwnership_dist {n : Nat} {P Q : NaInvPoolName → Location → IProp GF}
    (h : ∀ tid l, P tid l ≡{n}≡ Q tid l) (tid : NaInvPoolName) (vs : List Value) :
    shrOwnership P tid vs ≡{n}≡ shrOwnership Q tid vs := by
  unfold shrOwnership
  split
  · exact h _ _
  · exact .rfl

theorem shr_type_contractive (κ : Lft) : TypeContractive (sharedRef (GF := GF) κ) := by
  intro n a b h
  have prior (m : Nat) (hm : m < n) (tid : NaInvPoolName) (l : Location) :
      a.shared κ tid l ≡{m}≡ b.shared κ tid l := by
    cases n with
    | zero => exact (Nat.not_lt_zero _ hm).elim
    | succ n =>
      exact (h.2.2 κ tid l).le (Nat.le_of_lt_succ hm)
  refine ⟨rfl, ?_, ?_⟩
  · intro tid vs m hm
    exact shrOwnership_dist (prior m hm) tid vs
  · intro outer tid l
    change fracturedShared (shrOwnership (a.shared κ)) outer tid l ≡{n}≡
      fracturedShared (shrOwnership (b.shared κ)) outer tid l
    unfold fracturedShared
    exact exists_ne fun vs => sep_ne.ne .rfl
      (Contractive.distLater_dist (f := BIBase.later) (fun m hm =>
        shrOwnership_dist (prior m hm) tid vs))

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed
