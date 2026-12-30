import AlgebraicFPP.ConnectedEigenline
import AlgebraicFPP.RationalHomDifferential

/-! A scalar difference between two infinitesimal actions integrates to an algebraic character. The ambient representations may be infinite-dimensional. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

open TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ B
variable (hp : AlgebraicPointsSeparate B)

variable [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  (hc : ∀ x : B, x * x = x → x = 0 ∨ x = 1)

include hp hc in
theorem character_of_intertwiner
    {U V : Type} [AddCommGroup U] [Module ℂ U] [TauCeti.Comodule ℂ B U]
    [AddCommGroup V] [Module ℂ V] [d : TauCeti.Comodule ℂ B V]
    (e : U →ₗ[ℂ] V) (he : ∃ u, e u ≠ 0) (χ : 𝔨 → ℂ)
    (hχ : ∀ D u, lieAction (B := B) V D (e u) - e (lieAction (B := B) U D u) = χ D • e u) :
    ∃ z : GroupLike ℂ B, ∀ D, tangentFunctional B D (z : B) = χ D := by
  obtain ⟨u,hu⟩ := he
  obtain ⟨W,hW,hw⟩ := TauCeti.Subcomodule.exists_finite_subcomodule_mem
    (R := ℂ) (C := B) u
  letI : FiniteDimensional ℂ W := hW
  letI := W.instComodule
  letI := homComodule W.instComodule d hp
  let f : W →ₗ[ℂ] V := e.comp W.subtype.toLinearMap
  have hf : f ≠ 0 := fun h ↦ hu (LinearMap.congr_fun h (⟨u,hw⟩ : W))
  apply character_of_eigenvector hp hc f hf χ
  intro D
  apply LinearMap.ext
  intro w
  refine (hom_differential hp W.instComodule d D f w).trans ?_
  have h : lieAction (B := B) U D w.val = (lieAction (B := B) W D w).val :=
    differential_natural D W.subtype w
  change lieAction (B := B) V D (e w.val) - e (lieAction (B := B) W D w).val =
    χ D • e w.val
  rw [← h,hχ]

end ClassicalFPP.CompactFactor
