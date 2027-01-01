import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagJointRotation
import AlgebraicFPP.IntegralFlagRotationLift

/-! Lifting a rotation on any prescribed subspace with a fixed family of vectors. -/
noncomputable section
open Module Representation Langlands.RealCoveringGroups
  Langlands.LinearAlgebraicGroups
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2600
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CompactFactor
open RationalComodule Variation OrdinaryGrading.RowRotation

variable {A V : Type} [CommRing A] [HopfAlgebra ℝ A]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V)
  {D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)}
  {Z : AlgebraicGroupLieAlgebra ℝ A}


variable {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (d : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) W) (K : ABPTV.CompactRealization A)
local notation "ρ" => (pointRepresentation c).comp K.complexPoints
local notation "σ" => (pointRepresentation d).comp K.complexPoints


variable {J T : Type} [Fintype J] [DecidableEq J] (u : J → V) (w : T → V)

theorem rotations_fix (h : ∀ i j, i ≠ j →
    ∃ D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A),
      (CoordinateConjugation.complexification A).tangent D = D ∧
      infinitesimal c D (u i) = -u j ∧ infinitesimal c D (u j) = u i ∧
      (∀ l, l ≠ i → l ≠ j → infinitesimal c D (u l) = 0) ∧
      (∀ t, infinitesimal c D (w t) = 0) ∧
      (∀ x, infinitesimal d D x = 0)) :
    SectionSix.HasRotations (ρ) u (fun k ↦ (σ) k = 1 ∧ ∀ t, (ρ) k (w t) = w t) := by
  apply ContainsPlanes.rotations
  · intro i j hij a b hab
    obtain ⟨D,hr,hu,hv,hz,hw,hd⟩ := h i j hij
    obtain ⟨k,hk,hk',hk''⟩ := rotate_rows c d K hr hab
    exact ⟨k,⟨LinearMap.ext fun x ↦ hk'' x (hd x),fun t ↦ hk' _ (hw t)⟩,
      (hk _ _ hu hv).1,(hk _ _ hu hv).2,fun l hi hj ↦ hk' _ (hz l hi hj)⟩
  · exact ⟨map_one _,fun t ↦ by rw [map_one,End.one_apply]⟩
  · rintro g k ⟨hg,hu⟩ ⟨hk,hv⟩
    exact ⟨by rw [map_mul,hg,hk,one_mul],fun t ↦ by rw [map_mul,End.mul_apply,hv,hu]⟩
  rintro g ⟨hg,hu⟩
  constructor
  · calc
      _ = (σ) g⁻¹ * (σ) g := by rw [hg,mul_one]
      _ = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
  intro t
  calc
    _ = (ρ) g⁻¹ ((ρ) g (w t)) := by rw [hu]
    _ = _ := by rw [← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply]

#print axioms rotations_fix
end ClassicalFPP.CompactFactor
