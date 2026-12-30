import SharedGK.Modules.Basic
import ClassicalFPP.NestedLeviCompactAction
import ClassicalFPP.NormalizedInducingEvaluation

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

open Matrix Langlands.RealCoveringGroups ClassicalFPP.NormalizedParabolic
open scoped Matrix.Norms.Operator ContDiff Manifold TensorProduct

namespace ClassicalFPP.MatrixNormalization

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] nestedBlockChartedSpace lieGroup_nestedBlock
  locallyCompactSpace_nestedBlockParabolic secondCountableTopology_nestedBlockParabolic
  locallyCompactSpace_typeAParabolic secondCountableTopology_typeAGeneralLinear

private local instance flagFiniteComplete (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance flagParabolicChart {I : Type*} [Fintype I] [LinearOrder I] (m : I → ℤ) :
    ChartedSpace ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -m i))
      (cocharacterMatrixStabilizer (B := ℝ) m) := typeAParabolicChartedSpace m

private local instance flagParabolicLie {I : Type*} [Fintype I] [LinearOrder I] (m : I → ℤ) :
    LieGroup 𝓘(ℝ, ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -m i))) ∞
      (cocharacterMatrixStabilizer (B := ℝ) m) := lieGroup_typeAParabolic m

private local instance flagLeviChart {I : Type*} [Fintype I] [LinearOrder I] (m : I → ℤ) :
    ChartedSpace ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -m i) ⊓
      Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -(-m i)))
      (typeAParabolicLeviSubgroup m) := typeAParabolicLeviChartedSpace m

private local instance flagLeviLie {I : Type*} [Fintype I] [LinearOrder I] (m : I → ℤ) :
    LieGroup 𝓘(ℝ, ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -m i) ⊓
      Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -(-m i)))) ∞
      (typeAParabolicLeviSubgroup m) := lieGroup_typeAParabolicLevi m

variable {J A D B C : Type*} [Fintype J] [LinearOrder J]
  [Fintype A] [LinearOrder A] [Fintype D] [LinearOrder D]
  [Fintype B] [LinearOrder B] [Fintype C] [LinearOrder C]

local notation "m[" e "]" => typeATwoBlockWeights (e)
local notation "n[" e "," f "]" => nestedBlockWeights (e) (f)
local notation "P[" e "," f "]" => cocharacterMatrixStabilizer (B := ℝ) n[e,f]
local notation "L[" e "," f "]" => typeAParabolicLeviSubgroup n[e,f]
local notation "N[" e "," f "]" => ↥(nestedBlockParabolic (e) (f))
local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "M[" e "]" => (K).comap (typeAParabolicLeviSubgroup m[e]).subtype
local notation "D[" e "," f "]" => matrixParabolicInLevi m[e] n[e,f]
local notation "T[" e "," f "]" => ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -n[e,f] i))
local notation "T_L[" e "," f "]" => ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -n[e,f] i) ⊓
  Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -(-n[e,f] i)))
local notation "I_P[" e "," f "]" => 𝓘(ℝ, T[e,f])
local notation "I_L[" e "," f "]" => 𝓘(ℝ, T_L[e,f])
local notation "c_P[" e "," f "]" => Subgroup.inclusion
  (show nestedBlockCompact e f ≤ P[e,f] from inf_le_left)
local notation "c_D[" e "," f "]" => Subgroup.inclusion
  (show D[e,f] ⊓ M[e] ≤ D[e,f] from inf_le_left)
local notation "χ_N[" e "," f "," ν "," μ "]" => normalizedParameterCharacter halfModularCharacter
  (nestedBlockLog (e) (f)) (stagedBlockParameter (ν) (μ))

/-- The original fine normalized character, expressed on the original weighted flag parabolic. -/
def fineFlagNormalizedCharacter (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C)
    (ν μ : (ℝ × ℝ) →ₗ[ℝ] ℂ) : P[e,f] →* ℂˣ :=
  (χ_N[e,f,ν,μ]).comp (nestedBlockFlagEquiv e f).symm.toMulEquiv.toMonoidHom

theorem contMDiff_fineFlagNormalizedCharacter (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C)
    (ν μ : (ℝ × ℝ) →ₗ[ℝ] ℂ) :
    ContMDiff I_P[e,f] 𝓘(ℝ, ℂ) ∞ (fineFlagNormalizedCharacter e f ν μ) :=
  (contMDiff_normalizedNestedCharacter e f (stagedBlockParameter ν μ)).comp
    (contMDiff_nestedBlockFlagEquiv e f).2

theorem fineFlagNormalizedCharacter_comp_flag (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C)
    (ν μ : (ℝ × ℝ) →ₗ[ℝ] ℂ) :
    (fineFlagNormalizedCharacter e f ν μ).comp (nestedBlockFlagEquiv e f).toMulEquiv.toMonoidHom =
      χ_N[e,f,ν,μ] := by
  apply MonoidHom.ext
  intro g
  change χ_N[e,f,ν,μ] ((nestedBlockFlagEquiv e f).symm (nestedBlockFlagEquiv e f g)) = _
  rw [ContinuousMulEquiv.symm_apply_apply]

theorem fineFlagNormalizedCharacter_comp_compact_eq_one
    (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) (ν μ : (ℝ × ℝ) →ₗ[ℝ] ℂ) :
    (fineFlagNormalizedCharacter e f ν μ).comp c_P[e,f] = 1 := by
  apply MonoidHom.ext
  intro c
  change χ_N[e,f,ν,μ] (nestedBlockCompactInclusion e f c) = 1
  exact DFunLike.congr_fun (normalizedNestedCharacter_comp_compact_eq_one e f
    (stagedBlockParameter ν μ)) c

theorem fineFlagLeviRetraction_comp_compact (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    (typeAParabolicLeviRetraction n[e,f]).comp c_P[e,f] =
      ((matrixStageRetraction m[e] n[e,f]).comp c_D[e,f]).comp
        (nestedLeviCompactEquiv e f).toMulEquiv.toMonoidHom := by
  have hc : (nestedBlockFlagEquiv e f).toMulEquiv.toMonoidHom.comp
      (nestedBlockCompactInclusion e f) = c_P[e,f] := by
    apply MonoidHom.ext
    intro c
    exact (nestedBlockFlagEquiv e f).apply_symm_apply (c_P[e,f] c)
  calc
    _ = (typeAParabolicLeviRetraction n[e,f]).comp
        ((nestedBlockFlagEquiv e f).toMulEquiv.toMonoidHom.comp
          (nestedBlockCompactInclusion e f)) := by rw [hc]
    _ = ((typeAParabolicLeviRetraction n[e,f]).comp
        (nestedBlockFlagEquiv e f).toMulEquiv.toMonoidHom).comp
          (nestedBlockCompactInclusion e f) := by rw [MonoidHom.comp_assoc]
    _ = ((matrixStageRetraction m[e] n[e,f]).comp (nestedLeviStageProjection e f)).comp
          (nestedBlockCompactInclusion e f) := by rw [nestedLeviStageRetraction_projection e f]
    _ = (matrixStageRetraction m[e] n[e,f]).comp
        ((nestedLeviStageProjection e f).comp (nestedBlockCompactInclusion e f)) := by
          rw [MonoidHom.comp_assoc]
    _ = (matrixStageRetraction m[e] n[e,f]).comp
        (c_D[e,f].comp (nestedLeviCompactEquiv e f).toMulEquiv.toMonoidHom) := by
          rw [nestedLeviCompactEquiv_projection e f]
    _ = _ := by rw [MonoidHom.comp_assoc]

/-- The fine normalized inducing differential retains the original flag isomorphism and all complex directions. -/
theorem fineFlagNormalizedInducingAction_pullback
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) (ν μ : (ℝ × ℝ) →ₗ[ℝ] ℂ)
    (σ : (ℂ ⊗[ℝ] GroupLieAlgebra I_L[e,f] L[e,f]) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (X : ℂ ⊗[ℝ] GroupLieAlgebra I_P[e,f] N[e,f]) (v : V) :
    normalizedParabolicInducingLieAction (IP := I_P[e,f]) (IL := I_L[e,f])
      (typeAParabolicLeviRetraction n[e,f]) (contMDiff_typeAParabolicLeviRetraction n[e,f])
      (fineFlagNormalizedCharacter e f ν μ) (contMDiff_fineFlagNormalizedCharacter e f ν μ) σ
      ((LieGroups.homLieDifferential (I := I_P[e,f]) (J := I_P[e,f])
        (nestedBlockFlagEquiv e f).toMulEquiv.toMonoidHom).toLinearMap.baseChange ℂ X) v =
      normalizedParabolicInducingLieAction (IP := I_P[e,f]) (IL := I_L[e,f])
        ((typeAParabolicLeviRetraction n[e,f]).comp (nestedBlockFlagEquiv e f).toMulEquiv.toMonoidHom)
        (contMDiff_nestedFineLeviRetraction e f) χ_N[e,f,ν,μ]
        (contMDiff_normalizedNestedCharacter e f (stagedBlockParameter ν μ)) σ X v := by
  have h := normalizedInducingEvaluation
    (nestedBlockFlagEquiv e f).toMulEquiv.toMonoidHom (contMDiff_nestedBlockFlagEquiv e f).1
    (typeAParabolicLeviRetraction n[e,f]) (contMDiff_typeAParabolicLeviRetraction n[e,f])
    ((typeAParabolicLeviRetraction n[e,f]).comp (nestedBlockFlagEquiv e f).toMulEquiv.toMonoidHom)
    (contMDiff_nestedFineLeviRetraction e f)
    (MonoidHom.id L[e,f]) contMDiff_id (by rw [MonoidHom.id_comp])
    (fineFlagNormalizedCharacter e f ν μ) (contMDiff_fineFlagNormalizedCharacter e f ν μ)
    σ σ (LinearMap.id) (by
      intro Y w
      rw [LieGroups.homLieDifferential_id, ContinuousLinearMap.id_apply]
      rfl) X v
  simpa only [LinearMap.id_apply, fineFlagNormalizedCharacter_comp_flag e f ν μ] using h

end ClassicalFPP.MatrixNormalization
