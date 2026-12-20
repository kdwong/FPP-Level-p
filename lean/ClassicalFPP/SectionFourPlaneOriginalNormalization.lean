import ClassicalFPP.SectionFourPlaneOriginalParabolic

/-! The differential of the actual normalized line--plane character. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open ClassicalFPP.NormalizedParabolic
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "Iₚ" => 𝓘(ℝ, planeRealParabolicAlgebra)
local notation "Iₘ" => 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)
local notation "𝔭" => GroupLieAlgebra Iₚ planeRealParabolicGroup

/-- The parameters of the absolute determinant characters of the line
and the plane, respectively. -/
def planeExponentFunctional (x t : ℂ) : (ℝ × ℝ) →ₗ[ℝ] ℂ :=
  x • ((Algebra.linearMap ℝ ℂ).comp (LinearMap.fst ℝ ℝ ℝ)) +
    t • ((Algebra.linearMap ℝ ℂ).comp (LinearMap.snd ℝ ℝ ℝ))

@[simp] theorem planeExponentFunctional_apply (x t : ℂ) (a b : ℝ) :
    planeExponentFunctional x t (a, b) = x * (a : ℂ) + t * (b : ℂ) := rfl

/-- The original absolute determinant character, including the positive
square root of the parabolic modulus character. -/
def planeNormalizedCharacter (x t : ℂ) : planeRealParabolicGroup →* ℂˣ :=
  normalizedParameterCharacter halfModularCharacter (blockLog planeBlockIndices)
    (planeExponentFunctional x t)

theorem planeNormalizedCharacter_smooth (x t : ℂ) :
    ContMDiff Iₚ 𝓘(ℝ, ℂ) ∞ (planeNormalizedCharacter x t) :=
  contMDiff_normalizedBlockCharacter planeBlockIndices (planeExponentFunctional x t)

/-- The scalar part of the normalized matrix-parabolic inducing action. -/
def planeNormalizingDifferential (x t : ℂ) : planeParabolic →ₗ[ℂ] ℂ :=
  t • planeDeterminantCharacter + x • planeLine + parabolicHalfTrace planeNilradicalAdjoint

theorem planeNormalizingDifferential_apply (x t : ℂ) (Y : planeParabolic) :
    planeNormalizingDifferential x t Y =
      t * (Y.val 0 0 + Y.val 1 1) + x * Y.val 2 2 +
        (2 * Y.val 2 2 - Y.val 0 0 - Y.val 1 1) / 2 := by
  change t * _ + x * _ + (1 / 2 : ℂ) *
    LinearMap.trace ℂ (Fin 2 → ℂ) (nilradicalAction Y.val) = _
  rw [nilradicalAction_trace]
  simp only [planeDeterminantCharacter, planeLine, LinearMap.coe_mk, AddHom.coe_mk]
  ring

/-- The original normalized scalar term on traceless symmetric directions. -/
theorem planeNormalizingDifferential_part (x t : ℂ) (Y : symmetricTracefree) :
    planeNormalizingDifferential x t (planeParabolicPart Y) =
      (x - t + 3 / 2) * Y.val 2 2 := by
  change t * planeDeterminantCharacter (planeParabolicPart Y) +
    x * planeLine (planeParabolicPart Y) +
      parabolicHalfTrace planeNilradicalAdjoint (planeParabolicPart Y) = _
  rw [planeParabolicPart_determinant, planeParabolicPart_line, planeParabolicPart_halfTrace]
  ring

/-- The two logarithmic determinant differentials are the trace of the
last coordinate line and the trace of the first two coordinates. -/
theorem planeBlockTraceDifferential (X : 𝔭) :
    blockTraceDifferential planeBlockIndices X =
      let Y := LieGroups.unitsLieAlgebraEquiv
        (LieGroups.homLieDifferential (I := Iₚ) (J := Iₘ) (planeRealParabolicGroup).subtype X)
      (Y 2 2, Y 0 0 + Y 1 1) := by
  rw [blockTraceDifferential_eq_matrix]
  simp [Matrix.trace, Matrix.diag, Matrix.submatrix, planeBlockIndices, Fin.sum_univ_succ,
    matrixGroupLieDifferential]
  exact ⟨rfl, rfl⟩

/-- The scalar differential of the actual normalized character agrees
with the scalar term of the matrix-parabolic action. -/
theorem planeNormalizedCharacter_differential (x t : ℂ) (X : 𝔭) :
    scalarCharacterLieDifferential (planeNormalizedCharacter x t)
        (planeNormalizedCharacter_smooth x t) X =
      planeNormalizingDifferential x t (planeOriginalParabolicLieEquiv (1 ⊗ₜ[ℝ] X)) := by
  change scalarCharacterLieDifferential
    (normalizedParameterCharacter halfModularCharacter (blockLog planeBlockIndices)
      (planeExponentFunctional x t)) _ X = _
  rw [normalizedBlockCharacter_differential, planeBlockTraceDifferential,
    planeNormalizingDifferential_apply, planeOriginalParabolicLieEquiv_tmul,
    generalLinearMatrixLieEquiv_tmul]
  simp only [LinearMap.add_apply, planeExponentFunctional_apply, halfRootFunctional_apply,
    Fintype.card_fin, one_smul, realMatrixLieInclusion_apply]
  push_cast
  ring

/-- The equality of normalized character differentials holds on the
whole complexified parabolic tangent algebra. -/
theorem planeNormalizedCharacter_complexified_differential (x t : ℂ) :
    (scalarCharacterLieDifferential (planeNormalizedCharacter x t)
      (planeNormalizedCharacter_smooth x t)).toLinearMap.liftBaseChange ℂ =
        (planeNormalizingDifferential x t).comp planeOriginalParabolicLieEquiv.toLinearEquiv.toLinearMap := by
  apply LinearMap.ext
  intro Z
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | add Z Z' hZ hZ' => simp only [map_add, hZ, hZ']
  | tmul z X =>
    have h := planeNormalizedCharacter_differential x t X
    have hz : z ⊗ₜ[ℝ] X = z • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    change _ = planeNormalizingDifferential x t (planeOriginalParabolicLieEquiv (z ⊗ₜ[ℝ] X))
    rw [hz, map_smul, map_smul, map_smul, LinearMap.liftBaseChange_tmul, one_smul]
    exact congrArg (fun c : ℂ ↦ z • c) h

end ClassicalFPP.SectionFour.RealPlane
