import ClassicalFPP.SectionFourPlaneCompactCircleSymmetric

/-! The actual differential of the defining special orthogonal action. -/

noncomputable section
open Matrix Representation Langlands.RealCoveringGroups
open scoped Manifold ContDiff TensorProduct Matrix.Norms.Operator SpecialOrthogonalCayley
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "Iₖ" => 𝓘(ℝ, planeCompactRealModel)
local notation "Iₘ" => 𝓘(ℝ, Mat)
local notation "Iᵥ" => 𝓘(ℝ, Fin 3 → ℂ)

private def fixedMulVec (v : Fin 3 → ℂ) : Mat →L[ℝ] (Fin 3 → ℂ) :=
  (((Matrix.mulVecBilin ℂ ℂ).flip v).restrictScalars ℝ).toContinuousLinearMap

theorem planeDefiningRepresentation_differential
    (X : GroupLieAlgebra Iₖ planeCompactGroup) (v : Fin 3 → ℂ) :
    finiteRepresentationDifferential inferInstance planeDefiningRepresentation
      planeDefiningRepresentation_smooth X v = planeMatrixVelocity X *ᵥ v := by
  have he := finiteOrbitDerivative_map inferInstance planeDefiningRepresentation
    (LinearEquiv.refl ℂ (Fin 3 → ℂ)) planeDefiningRepresentation_smooth v X
  change finiteRepresentationDifferential inferInstance planeDefiningRepresentation
    planeDefiningRepresentation_smooth X v =
      mfderiv Iₖ Iᵥ (fun g : planeCompactGroup ↦ planeCompactMatrix g *ᵥ v) 1 X at he
  rw [he]
  let L := fixedMulVec v
  change mfderiv Iₖ Iᵥ (L ∘ planeCompactMatrix) 1 X = _
  rw [mfderiv_comp (1 : planeCompactGroup)
    L.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
    (planeCompactMatrix_smooth.mdifferentiableAt (by simp)),
    L.hasFDerivAt.hasMFDerivAt.mfderiv, planeCompactMatrix_mfderiv]
  rfl

theorem planeDefiningRepresentation_complexified_differential
    (Z : ℂ ⊗[ℝ] GroupLieAlgebra Iₖ planeCompactGroup) (v : Fin 3 → ℂ) :
    complexifiedFiniteRepresentationDifferential inferInstance
      planeDefiningRepresentation planeDefiningRepresentation_smooth Z v =
        (planeCompactLieEquiv Z).val *ᵥ v := by
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | add Z W hZ hW =>
      simp only [map_add, LinearMap.add_apply, hZ, hW]
      change _ = ((planeCompactLieEquiv Z).val + (planeCompactLieEquiv W).val) *ᵥ v
      rw [Matrix.add_mulVec]
  | tmul z X =>
      rw [complexifiedFiniteRepresentationDifferential_tmul,
        LinearMap.smul_apply, planeDefiningRepresentation_differential,
        planeCompactLieEquiv_tmul]
      simp only [Matrix.smul_mulVec]

/-- The actual differentiated action, transported to the fixed compact
orthogonal Lie algebra. -/
def planeDefiningLieHom : compactLie →ₗ⁅ℂ⁆ Module.End ℂ (Fin 3 → ℂ) :=
  (complexifiedFiniteRepresentationLieHom inferInstance planeDefiningRepresentation
    planeDefiningRepresentation_smooth).comp planeCompactLieEquiv.symm.toLieHom

theorem planeDefiningLieHom_apply (Y : compactLie) (v : Fin 3 → ℂ) :
    planeDefiningLieHom Y v = Y.val *ᵥ v := by
  change complexifiedFiniteRepresentationDifferential inferInstance
    planeDefiningRepresentation planeDefiningRepresentation_smooth
      (planeCompactLieEquiv.symm Y) v = Y.val *ᵥ v
  rw [planeDefiningRepresentation_complexified_differential,
    planeCompactLieEquiv.apply_symm_apply]

instance planeDefiningLieRingModule : LieRingModule compactLie (Fin 3 → ℂ) :=
  LieRingModule.compLieHom (Fin 3 → ℂ) planeDefiningLieHom

instance planeDefiningLieModule : LieModule ℂ compactLie (Fin 3 → ℂ) :=
  LieModule.compLieHom (Fin 3 → ℂ) planeDefiningLieHom

theorem planeDefiningHighest_primitive :
    compact_sl2.HasPrimitiveVectorWith planeDefiningHighest (2 : ℂ) := by
  constructor
  · intro h
    have he := congrArg (fun v : Fin 3 → ℂ ↦ v 0) h
    norm_num [planeDefiningHighest] at he
  · change planeDefiningLieHom cartanH planeDefiningHighest =
      (2 : ℂ) • planeDefiningHighest
    rw [planeDefiningLieHom_apply, cartanH_matrix]
    funext i
    fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
        planeDefiningHighest, Complex.I_sq] <;> ring_nf <;> norm_num [Complex.I_sq]
  · change planeDefiningLieHom raisingE planeDefiningHighest = 0
    rw [planeDefiningLieHom_apply, raisingE_matrix]
    funext i
    fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
        planeDefiningHighest, Complex.I_sq] <;> ring_nf <;> norm_num [Complex.I_sq]

end ClassicalFPP.SectionFour.RealPlane
