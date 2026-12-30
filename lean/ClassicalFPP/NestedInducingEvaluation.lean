import SharedGK.Modules.Basic
import ClassicalFPP.NormalizedInducingEvaluation
import ClassicalFPP.NestedLeviInducingStages

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 100000

open Matrix Langlands.RealCoveringGroups ClassicalFPP.NormalizedParabolic
open scoped Matrix.Norms.Operator ContDiff Manifold TensorProduct

namespace ClassicalFPP.MatrixNormalization

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] nestedBlockChartedSpace lieGroup_nestedBlock
  nestedLeviStageChartedSpace lieGroup_nestedLeviStage
  locallyCompactSpace_nestedBlockParabolic secondCountableTopology_nestedBlockParabolic
  locallyCompactSpace_nestedLeviStage secondCountableTopology_nestedLeviStage
  locallyCompactSpace_typeAParabolic locallyCompactSpace_typeAGeneralLinear
  secondCountableTopology_typeAGeneralLinear

private local instance evaluationParabolicChart {I : Type*} [Fintype I] [LinearOrder I] (m : I → ℤ) :
    ChartedSpace ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -m i))
      (cocharacterMatrixStabilizer (B := ℝ) m) := typeAParabolicChartedSpace m

private local instance evaluationParabolicLie {I : Type*} [Fintype I] [LinearOrder I] (m : I → ℤ) :
    LieGroup 𝓘(ℝ, ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -m i))) ∞
      (cocharacterMatrixStabilizer (B := ℝ) m) := lieGroup_typeAParabolic m

private local instance evaluationLeviChart {I : Type*} [Fintype I] [LinearOrder I] (m : I → ℤ) :
    ChartedSpace ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -m i) ⊓
      Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -(-m i)))
      (typeAParabolicLeviSubgroup m) := typeAParabolicLeviChartedSpace m

private local instance evaluationLeviLie {I : Type*} [Fintype I] [LinearOrder I] (m : I → ℤ) :
    LieGroup 𝓘(ℝ, ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -m i) ⊓
      Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -(-m i)))) ∞
      (typeAParabolicLeviSubgroup m) := lieGroup_typeAParabolicLevi m

private local instance evaluationParabolicComplete {I : Type*} [Fintype I] [LinearOrder I]
    (m : I → ℤ) : CompleteSpace ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -m i)) :=
  FiniteDimensional.complete ℝ _

private local instance evaluationLeviComplete {I : Type*} [Fintype I] [LinearOrder I]
    (m : I → ℤ) : CompleteSpace ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -m i) ⊓
      Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -(-m i))) :=
  FiniteDimensional.complete ℝ _

variable {J A D B C : Type*} [Fintype J] [LinearOrder J]
  [Fintype A] [LinearOrder A] [Fintype D] [LinearOrder D]
  [Fintype B] [LinearOrder B] [Fintype C] [LinearOrder C]

local notation "m[" e "]" => typeATwoBlockWeights (e)
local notation "n[" e "," f "]" => nestedBlockWeights (e) (f)
local notation "P[" e "]" => cocharacterMatrixStabilizer (B := ℝ) m[e]
local notation "L[" e "]" => typeAParabolicLeviSubgroup m[e]
local notation "N[" e "," f "]" => ↥(nestedBlockParabolic (e) (f))
local notation "D[" e "," f "]" => matrixParabolicInLevi m[e] n[e,f]
local notation "T[" m "]" => ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -(m) i))
local notation "T_L[" m "]" => ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -(m) i) ⊓
  Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -(-(m) i)))
local notation "I_P[" e "]" => 𝓘(ℝ, T[m[e]])
local notation "I_N[" e "," f "]" => 𝓘(ℝ, T[n[e,f]])
local notation "I_D[" f "]" => 𝓘(ℝ, Matrix A A ℝ × T[m[f]])
local notation "I_L[" e "]" => 𝓘(ℝ, T_L[m[e]])
local notation "I_F[" e "," f "]" => 𝓘(ℝ, T_L[n[e,f]])

/-- The original outer Levi projection factors through the actual intermediate parabolic. -/
theorem nestedLeviStageProjection_subtype (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    (typeAParabolicLeviRetraction m[e]).comp (nestedBlockParabolic e f).subtype =
      (D[e,f]).subtype.comp (nestedLeviStageProjection e f) := rfl

theorem contMDiff_nestedLeviStage_subtype (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    ContMDiff I_D[f] I_L[e] ∞ (D[e,f]).subtype := by
  apply TauCeti.Lie.contMDiff_of_continuous_monoidHom (I := I_D[f]) (I' := I_L[e])
  exact continuous_subtype_val

/-- An intermediate parabolic evaluation gives the original fine normalized inducing evaluation. -/
theorem normalizedNestedInducingEvaluation
    {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) (ν μ : (ℝ × ℝ) →ₗ[ℝ] ℂ)
    (τ : (ℂ ⊗[ℝ] GroupLieAlgebra I_L[e] L[e]) →ₗ⁅ℂ⁆ Module.End ℂ U)
    (σ : (ℂ ⊗[ℝ] GroupLieAlgebra I_F[e,f]
      (typeAParabolicLeviSubgroup n[e,f])) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (F : U →ₗ[ℂ] V)
    (hF : ∀ Y u, F (τ (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential
        (I := I_D[f]) (J := I_L[e]) (D[e,f]).subtype Y) u) =
      normalizedParabolicInducingLieAction (IP := I_D[f]) (IL := I_F[e,f])
        (matrixStageRetraction m[e] n[e,f]) (contMDiff_matrixStageRetraction_nested e f)
        (normalizedParameterCharacter halfModularCharacter ((blockLog f).comp
          (nestedLeviStageSecond e f)) μ) (contMDiff_normalizedLeviStageCharacter e f μ)
        σ (1 ⊗ₜ[ℝ] Y) (F u))
    (X : ℂ ⊗[ℝ] GroupLieAlgebra I_N[e,f] N[e,f]) (u : U) :
    F (normalizedParabolicInducingLieAction (IP := I_P[e]) (IL := I_L[e])
      (typeAParabolicLeviRetraction m[e]) (contMDiff_typeAParabolicLeviRetraction m[e])
      (normalizedParameterCharacter halfModularCharacter (blockLog e) ν)
      (contMDiff_normalizedBlockCharacter e ν) τ
      ((LieGroups.homLieDifferential (I := I_N[e,f]) (J := I_P[e])
        (nestedBlockParabolic e f).subtype).toLinearMap.baseChange ℂ X) u) =
      normalizedParabolicInducingLieAction (IP := I_N[e,f]) (IL := I_F[e,f])
        ((typeAParabolicLeviRetraction n[e,f]).comp
          (nestedBlockFlagEquiv e f).toMulEquiv.toMonoidHom)
        (contMDiff_nestedFineLeviRetraction e f)
        (normalizedParameterCharacter halfModularCharacter (nestedBlockLog e f)
          (stagedBlockParameter ν μ))
        (contMDiff_normalizedNestedCharacter e f (stagedBlockParameter ν μ)) σ X (F u) := by
  rw [normalizedNestedInducingLieAction_stages e f ν μ σ]
  exact normalizedInducingEvaluation
    (nestedBlockParabolic e f).subtype (contMDiff_nestedBlock_inclusion e f)
    (typeAParabolicLeviRetraction m[e]) (contMDiff_typeAParabolicLeviRetraction m[e])
    (nestedLeviStageProjection e f) (contMDiff_nestedLeviStageProjection e f)
    (D[e,f]).subtype (contMDiff_nestedLeviStage_subtype e f)
    (nestedLeviStageProjection_subtype e f)
    (normalizedParameterCharacter halfModularCharacter (blockLog e) ν)
    (contMDiff_normalizedBlockCharacter e ν) τ _ F hF X u

end ClassicalFPP.MatrixNormalization
