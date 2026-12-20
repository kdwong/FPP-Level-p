import ClassicalFPP.HarishChandraAutomorphism
import ClassicalFPP.SectionFourPlaneOriginalCompactInduction

/-! The inverse-transpose twist of the actual plane Harish-Chandra module. -/

noncomputable section
open Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance planeHarishChandraReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

private local instance planeHarishChandraTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

local notation "I₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)

/-- Inverse transpose fixes the actual full orthogonal plane group. -/
theorem planeOriginalPlaneCompact_inverseTranspose
    (g : planeOriginalPlaneCompact) :
    generalLinearInverseTranspose g.val = g.val := by
  have ho := (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp
    ((mem_typeAGeneralLinearOrthogonalSubgroup g.val).mp g.property)
  have hi : g.val.inv = g.val.val.transpose := left_inv_eq_right_inv g.val.inv_val ho
  apply Units.ext
  rw [generalLinearInverseTranspose_val, hi, Matrix.transpose_transpose]

variable {D : Type*} [AddCommGroup D] [Module ℂ D]

/-- The negative-transpose twist of the actual plane Lie action retains
the same original compact representation and is again a Harish-Chandra module. -/
theorem planeOriginalHarishChandra_contragredient
    (ρ : Representation ℂ planeOriginalPlaneCompact D)
    (σ : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ D)
    (h : IsHarishChandraModule (IG := I₂) (IK := Iₒ)
      planeOriginalPlaneCompact.subtype ρ
      (σ.comp (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom)) :
    IsHarishChandraModule (IG := I₂) (IK := Iₒ)
      planeOriginalPlaneCompact.subtype ρ
      ((σ.comp (negativeTransposeLieEquiv 2).toLieHom).comp
        (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom) := by
  let θ := generalLinearInverseTranspose (n := 2)
  have hfix : θ.toMonoidHom.comp planeOriginalPlaneCompact.subtype =
      planeOriginalPlaneCompact.subtype :=
    MonoidHom.ext planeOriginalPlaneCompact_inverseTranspose
  have ht := isHarishChandraModule_comp_automorphism
    planeOriginalPlaneCompact.subtype ρ
    (σ.comp (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom) h θ
    generalLinearInverseTranspose_smooth generalLinearInverseTranspose_smooth hfix
  have he : (σ.comp (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom).comp
      (complexificationLieEquiv (LieGroups.equivLieEquiv θ
        generalLinearInverseTranspose_smooth generalLinearInverseTranspose_smooth)).toLieHom =
      (σ.comp (negativeTransposeLieEquiv 2).toLieHom).comp
        (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom := by
    apply LieHom.ext
    intro Z
    change σ (generalLinearMatrixLieEquiv
      (complexificationLieHom (LieGroups.homLieHom θ.toMonoidHom
        generalLinearInverseTranspose_smooth) Z)) =
      σ (negativeTransposeLieEquiv 2 (generalLinearMatrixLieEquiv Z))
    rw [generalLinearInverseTranspose_complexified]
    rfl
  rwa [he] at ht

end ClassicalFPP.SectionFour.RealPlane
