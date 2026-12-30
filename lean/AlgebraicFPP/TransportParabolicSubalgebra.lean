import SharedGK.Modules.Basic
import AlgebraicFPP.TransportPositiveCartan
import AlgebraicFPP.TransportCartanPair
import ClassicalFPP.OppositeParabolicRoots

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 360000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing
namespace CartanPair
variable {g h : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  (e : g ≃ₗ⁅ℝ⁆ h)

local notation "E" => complexificationLieEquiv e

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A] (Q : CartanPair A h)
open TauCeti.Comodule

variable [IsKilling ℂ (ℂ ⊗[ℝ] g)] [IsKilling ℂ (ℂ ⊗[ℝ] h)]
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (R : ProperThetaStableParabolic Q B)
local notation "P₁" => inRealCoordinates e Q
local notation "D₁" => R.C.imageBy (E).symm
local notation "T₁" => R.C.imageTransport (E).symm
local notation "H₁" => (T₁).e R.grading

open Langlands.RealCoveringGroups
local notation "N" => nonnegativeRootSubalgebra (D₁).h H₁

theorem transported_imaginary :
    ∃ Y : (P₁).kReal, (H₁).val = Complex.I ⊗ₜ[ℝ] (Y : g) := by
  obtain ⟨x,hx⟩ := R.imaginary_compact
  have h : e.symm x.val ∈ (P₁).kReal :=
    (conjugateTheta_fixed e Q.theta _).mpr ((e.apply_symm_apply x.val).symm ▸ x.property)
  refine ⟨⟨_,h⟩,?_⟩
  change (E).symm R.grading.val = Complex.I ⊗ₜ[ℝ] e.symm x.val
  rw [hx]
  rfl

theorem transported_parabolic_mem (x : ℂ ⊗[ℝ] g) : x ∈ N ↔ E x ∈ R.q := by
  have r : R.q = nonnegativeRootSubalgebra R.C.h R.grading :=
    LieSubalgebra.toSubmodule_injective R.parabolic_eq_nonnegative_submodule
  have hmap : (D₁).h.map (E).toLieHom = R.C.h := (T₁).symm.subalgebra_map
  have he : (E).ofSubalgebras (D₁).h R.C.h hmap H₁ = R.grading :=
    Subtype.ext ((E).apply_symm_apply _)
  rw [r,nonnegativeRootSubalgebra_comap_of_complex_lieEquiv E _ _ hmap, he]
  rfl

theorem transported_parabolic_proper : N ≠ ⊤ := by
  intro he
  apply R.proper
  apply top_unique
  intro y _
  obtain ⟨x,rfl⟩ := (E).surjective y
  exact (transported_parabolic_mem e Q R x).mp (by rw [he]; trivial)

theorem transported_parabolic_theta (x : ℂ ⊗[ℝ] g) :
    (P₁).theta.toLinearMap.baseChange ℂ x ∈ N ↔ x ∈ N := by
  change complexificationLieEquiv (conjugateTheta e Q.theta) x ∈ N ↔ _
  rw [transported_parabolic_mem, transported_parabolic_mem, conjugateTheta_complex]
  exact R.theta_stable (E x)

end CartanPair
end ClassicalFPP
