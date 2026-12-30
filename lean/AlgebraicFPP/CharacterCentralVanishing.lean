import AlgebraicFPP.CompactEigenvector
import AlgebraicFPP.CompactCharacterIdeal
import AlgebraicFPP.HCObject

/-! A central element in the character ideal annihilates every infinitesimal character occurring with this compact line. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule UniversalEnvelopingAlgebra
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation]
  {X Y : HC.{0} R.pair}
local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "Z₀" => Subalgebra.center ℂ (U)
local notation "i₀" => UniversalEnvelopingAlgebra.ι ℂ
local notation "ρ" => UniversalEnvelopingAlgebra.lift ℂ X.obj.lieAction
theorem central_vanishing (η : GroupLike ℂ A)
    (v : X.obj.V) (hv : v ≠ 0)
    (he : ∀ k, X.obj.compactAction k v = R.point k (η:A) • v)
    {χ : (Z₀) →ₐ[ℂ] ℂ} (hχ : HasInfinitesimalCharacter X.obj.lieAction χ)
    {z : Z₀} (hz : z.val ∈ compactCharacterIdeal P.inclusion
      (fun D ↦ tangentFunctional A D (η:A))) : χ z = 0 := by
  have h : ∀ k, (inCoordinates R X).compactAction k v = R.point k (η:A) • v := he
  have hd := compact_eigenvector_differential (inCoordinates R X) v η h
  have hh := compactCharacterIdeal_kills P.inclusion _ X.obj.lieAction v hd hz
  rw [hχ z v] at hh
  exact (smul_eq_zero.mp hh).resolve_right hv

end ClassicalFPP.ABPTV
