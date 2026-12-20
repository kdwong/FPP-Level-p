import ClassicalFPP.TypeABlockNormalization

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Matrix Langlands.RealCoveringGroups ClassicalFPP.NormalizedParabolic
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace ClassicalFPP.MatrixNormalization

variable {J A D : Type*} [Fintype J] [LinearOrder J]
  [Fintype A] [LinearOrder A] [Fintype D] [LinearOrder D]

local notation "m[" e "]" => typeATwoBlockWeights (e)
local notation "P[" e "]" => cocharacterMatrixStabilizer (B := ℝ) m[e]
local notation "T[" e "]" => ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i : J ↦ -m[e] i))
local notation "I[" e "]" => 𝓘(ℝ, T[e])

attribute [local instance] parabolicChart parabolicLie parabolicComplete parabolicLocallyCompact

/-- Traces of the differentials of the two original block projections. -/
def blockTraceDifferential (e : J ≃ A ⊕ D) (X : GroupLieAlgebra I[e] P[e]) : ℝ × ℝ :=
  (Matrix.trace (LieGroups.unitsLieAlgebraEquiv
      (LieGroups.homLieDifferential (I := I[e]) (J := 𝓘(ℝ, Matrix A A ℝ))
        ((MonoidHom.fst (GL A ℝ) (GL D ℝ)).comp (leviBlocks e)) X)),
    Matrix.trace (LieGroups.unitsLieAlgebraEquiv
      (LieGroups.homLieDifferential (I := I[e]) (J := 𝓘(ℝ, Matrix D D ℝ))
        ((MonoidHom.snd (GL A ℝ) (GL D ℝ)).comp (leviBlocks e)) X)))

theorem blockLog_differential (e : J ≃ A ⊕ D) (X : GroupLieAlgebra I[e] P[e]) :
    mvfderiv I[e] (fun g ↦ (blockLog e g).toAdd) 1 X = blockTraceDifferential e X := by
  have hs := (contMDiff_blockLog e).mdifferentiableAt (by simp) (x := (1 : P[e]))
  apply Prod.ext
  · have h := TauCeti.mvfderiv_comp_apply_of_differentiableAt
      (ContinuousLinearMap.fst ℝ ℝ ℝ).differentiableAt hs X
    rw [ContinuousLinearMap.fderiv] at h
    exact h.symm.trans (logAbsDet_differential
      ((MonoidHom.fst (GL A ℝ) (GL D ℝ)).comp (leviBlocks e))
      (contMDiff_leviBlocks e).fst X)
  · have h := TauCeti.mvfderiv_comp_apply_of_differentiableAt
      (ContinuousLinearMap.snd ℝ ℝ ℝ).differentiableAt hs X
    rw [ContinuousLinearMap.fderiv] at h
    exact h.symm.trans (logAbsDet_differential
      ((MonoidHom.snd (GL A ℝ) (GL D ℝ)).comp (leviBlocks e))
      (contMDiff_leviBlocks e).snd X)

theorem contMDiff_normalizedBlockCharacter (e : J ≃ A ⊕ D)
    (ν : (ℝ × ℝ) →ₗ[ℝ] ℂ) :
    ContMDiff I[e] 𝓘(ℝ, ℂ) ∞
      (normalizedParameterCharacter halfModularCharacter (blockLog e) ν) := by
  rw [normalizedCharacter_eq_parameterCharacter]
  exact contMDiff_parameterCharacter _ (contMDiff_blockLog e) _

theorem normalizedBlockCharacter_differential (e : J ≃ A ⊕ D)
    (ν : (ℝ × ℝ) →ₗ[ℝ] ℂ) (X : GroupLieAlgebra I[e] P[e]) :
    scalarCharacterLieDifferential
      (normalizedParameterCharacter halfModularCharacter (blockLog e) ν)
      (contMDiff_normalizedBlockCharacter e ν) X =
        (ν + halfRootFunctional (A := A) (D := D)) (blockTraceDifferential e X) := by
  rw [scalarCharacterLieDifferential_eq_mvfderiv _ (contMDiff_normalizedBlockCharacter e ν)]
  have he : (fun g : P[e] ↦
      (normalizedParameterCharacter halfModularCharacter (blockLog e) ν g : ℂ)) =
        (fun g ↦ Complex.exp ((ν + halfRootFunctional (A := A) (D := D))
          (blockLog e g).toAdd)) := by
    funext g
    exact congrArg (fun χ : P[e] →* ℂˣ ↦ (χ g : ℂ))
      (normalizedCharacter_eq_parameterCharacter e ν)
  rw [he]
  have hzero : (blockLog e (1 : P[e])).toAdd = 0 := by rw [map_one]; rfl
  have h := normalized_exponential_mfderiv_affine I[e]
    (ν + halfRootFunctional (A := A) (D := D)) (0 : (ℝ × ℝ) →ₗ[ℝ] ℂ)
    (fun g ↦ (blockLog e g).toAdd) (fun _ : P[e] ↦ (1 : ℂ)) (1 : P[e])
    ((contMDiff_blockLog e).mdifferentiableAt (by simp)) mdifferentiableAt_const hzero X 0
  simpa only [zero_smul, add_zero, zero_mul, mul_one, mvfderiv_const,
    _root_.zero_apply, zero_add,
    blockLog_differential] using h

end ClassicalFPP.MatrixNormalization
