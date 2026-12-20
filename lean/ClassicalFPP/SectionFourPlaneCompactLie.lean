import ClassicalFPP.SectionFourPlaneCompactDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteRepresentationIrreducibility
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACayleyRotations

/-! Identification of the original complexified orbit differential with
the existing orthogonal matrix Lie action. -/

noncomputable section
open Representation Langlands.RealCoveringGroups
open scoped Manifold ContDiff TensorProduct Matrix.Norms.Operator SpecialOrthogonalCayley

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance] LieRing.ofAssociativeRing

local notation "Iₖ" => 𝓘(ℝ, planeCompactRealModel)

/-- The smooth compact group has the differentiability required for
its tangent Lie bracket. -/
instance planeCompactLieRegularity : LieGroup Iₖ (minSmoothness ℝ 3) planeCompactGroup :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

private local instance compactLieSourceReal : Module ℝ symmetricTracefree :=
  Module.restrictScalars ℝ ℂ symmetricTracefree

private local instance compactLieSourceTower : IsScalarTower ℝ ℂ symmetricTracefree :=
  IsScalarTower.restrictScalars ℝ ℂ symmetricTracefree

def planeCompactLieEquiv :
    (ℂ ⊗[ℝ] GroupLieAlgebra Iₖ planeCompactGroup) ≃ₗ⁅ℂ⁆ compactLie :=
  (exists_specialOrthogonalCayleyComplexLieEquiv_so_with_matrix (J := Fin 3) (β := Fin 1)).choose

theorem planeCompactLieEquiv_tmul (z : ℂ) (X : GroupLieAlgebra Iₖ planeCompactGroup) :
    (planeCompactLieEquiv (z ⊗ₜ[ℝ] X)).val = z • planeMatrixVelocity X := by
  ext a b
  exact (exists_specialOrthogonalCayleyComplexLieEquiv_so_with_matrix
    (J := Fin 3) (β := Fin 1)).choose_spec.1 z X a b

theorem planeSourceRepresentation_complexified_differential :
    complexifiedFiniteRepresentationLieHom inferInstance planeSourceRepresentation
        planeSourceRepresentation_smooth = sourceLieHom.comp planeCompactLieEquiv.toLieHom := by
  apply LieHom.ext
  intro Z
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | add Z Z' hZ hZ' => rw [map_add, map_add, hZ, hZ']
  | tmul z X =>
    apply LinearMap.ext
    intro Y
    apply Subtype.ext
    change (complexifiedFiniteRepresentationDifferential inferInstance planeSourceRepresentation
        planeSourceRepresentation_smooth (z ⊗ₜ[ℝ] X) Y).val =
      (planeCompactLieEquiv (z ⊗ₜ[ℝ] X)).val * Y.val -
        Y.val * (planeCompactLieEquiv (z ⊗ₜ[ℝ] X)).val
    rw [complexifiedFiniteRepresentationDifferential_tmul]
    change z • (finiteRepresentationDifferential inferInstance planeSourceRepresentation
        planeSourceRepresentation_smooth X Y).val = _
    rw [planeSourceRepresentation_differential, planeCompactLieEquiv_tmul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_sub]

theorem planeSourceRepresentation_transported_differential :
    (complexifiedFiniteRepresentationLieHom inferInstance planeSourceRepresentation
        planeSourceRepresentation_smooth).comp planeCompactLieEquiv.symm.toLieHom = sourceLieHom := by
  rw [planeSourceRepresentation_complexified_differential]
  apply LieHom.ext
  intro X
  simp only [LieHom.comp_apply, LieEquiv.coe_toLieHom, planeCompactLieEquiv.apply_symm_apply]

end ClassicalFPP.SectionFour.RealPlane
