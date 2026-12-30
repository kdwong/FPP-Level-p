import SharedGK.Modules.Basic
import ClassicalFPP.NestedLeviStage
import ClassicalFPP.NestedBlockLieGroup
import ClassicalFPP.NormalizedInducingStages
import ClassicalFPP.ModularCharacterEquiv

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
  locallyCompactSpace_nestedBlockParabolic secondCountableTopology_nestedBlockParabolic
  locallyCompactSpace_typeAParabolic locallyCompactSpace_typeAGeneralLinear
  secondCountableTopology_typeAGeneralLinear

private local instance stageParabolicChart {I : Type*} [Fintype I] [LinearOrder I] (m : I → ℤ) :
    ChartedSpace ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -m i))
      (cocharacterMatrixStabilizer (B := ℝ) m) := typeAParabolicChartedSpace m

private local instance stageParabolicLie {I : Type*} [Fintype I] [LinearOrder I] (m : I → ℤ) :
    LieGroup 𝓘(ℝ, ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -m i))) ∞
      (cocharacterMatrixStabilizer (B := ℝ) m) := lieGroup_typeAParabolic m

private local instance stageLeviChart {I : Type*} [Fintype I] [LinearOrder I] (m : I → ℤ) :
    ChartedSpace ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -m i) ⊓
      Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -(-m i)))
      (typeAParabolicLeviSubgroup m) := typeAParabolicLeviChartedSpace m

private local instance stageLeviLie {I : Type*} [Fintype I] [LinearOrder I] (m : I → ℤ) :
    LieGroup 𝓘(ℝ, ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -m i) ⊓
      Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -(-m i)))) ∞
      (typeAParabolicLeviSubgroup m) := lieGroup_typeAParabolicLevi m

private local instance stageParabolicComplete {I : Type*} [Fintype I] [LinearOrder I] (m : I → ℤ) :
    CompleteSpace ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -m i)) :=
  FiniteDimensional.complete ℝ _

private local instance stageParabolicSecondCountable {I : Type*} [Fintype I] [LinearOrder I]
    (m : I → ℤ) : SecondCountableTopology (cocharacterMatrixStabilizer (B := ℝ) m) :=
  TopologicalSpace.Subtype.secondCountableTopology _

private local instance stageLeviComplete {I : Type*} [Fintype I] [LinearOrder I] (m : I → ℤ) :
    CompleteSpace ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -m i) ⊓
      Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -(-m i))) :=
  FiniteDimensional.complete ℝ _

variable {J A D B C : Type*} [Fintype J] [LinearOrder J]
  [Fintype A] [LinearOrder A] [Fintype D] [LinearOrder D]
  [Fintype B] [LinearOrder B] [Fintype C] [LinearOrder C]

local notation "m[" e "]" => typeATwoBlockWeights (e)
local notation "n[" e "," f "]" => nestedBlockWeights (e) (f)
local notation "P[" e "]" => cocharacterMatrixStabilizer (B := ℝ) m[e]
local notation "N[" e "," f "]" => ↥(nestedBlockParabolic (e) (f))
local notation "D[" e "," f "]" => ↥(matrixParabolicInLevi m[e] n[e,f])
local notation "L[" e "," f "]" => typeAParabolicLeviSubgroup n[e,f]
local notation "Q[" f "]" => GL A ℝ × P[f]
local notation "T[" e "]" => ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -m[e] i))
local notation "T[" e "," f "]" => ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -n[e,f] i))
local notation "T_L[" e "," f "]" => ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -n[e,f] i) ⊓
  Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -(-n[e,f] i)))
local notation "I[" e "]" => 𝓘(ℝ, T[e])
local notation "I[" e "," f "]" => 𝓘(ℝ, T[e,f])
local notation "I_D[" f "]" => 𝓘(ℝ, Matrix A A ℝ × T[f])
local notation "I_L[" e "," f "]" => 𝓘(ℝ, T_L[e,f])
local notation "q[" e "," f "]" => matrixStageRetraction m[e] n[e,f]
local notation "r[" e "," f "]" => (typeAParabolicLeviRetraction n[e,f]).comp
  (nestedBlockFlagEquiv (e) (f)).toMulEquiv.toMonoidHom

private local instance stageProductChart (f : D ≃ B ⊕ C) :
    ChartedSpace (Matrix A A ℝ × T[f]) Q[f] :=
  prodChartedSpace (Matrix A A ℝ) (GL A ℝ) T[f] P[f]

private local instance stageProductLie (f : D ≃ B ⊕ C) : LieGroup I_D[f] ∞ Q[f] := by
  rw [modelWithCornersSelf_prod]
  exact Prod.instLieGroup (I := 𝓘(ℝ, Matrix A A ℝ)) (I' := I[f])

theorem locallyCompactSpace_nestedLeviStage (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    LocallyCompactSpace D[e,f] :=
  (nestedLeviStageEquiv e f).symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace

theorem secondCountableTopology_nestedLeviStage (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    SecondCountableTopology D[e,f] := by
  letI : SecondCountableTopology (typeAParabolicLeviSubgroup m[e]) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  exact TopologicalSpace.Subtype.secondCountableTopology _

attribute [local instance] locallyCompactSpace_nestedLeviStage secondCountableTopology_nestedLeviStage

/-- The actual parabolic in the outer Levi has the original product matrix atlas. -/
@[instance_reducible]
def nestedLeviStageChartedSpace (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    ChartedSpace (Matrix A A ℝ × T[f]) D[e,f] :=
  localHomeomorphPullbackChartedSpace (V := Matrix A A ℝ × T[f])
    (nestedLeviStageEquiv e f).symm.toHomeomorph.isLocalHomeomorph

theorem lieGroup_nestedLeviStage (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    letI : ChartedSpace (Matrix A A ℝ × T[f]) D[e,f] := nestedLeviStageChartedSpace e f
    LieGroup I_D[f] ∞ D[e,f] := by
  letI := nestedLeviStageChartedSpace e f
  exact localHomeomorphPullback_lieGroup (V := Matrix A A ℝ × T[f])
    (nestedLeviStageEquiv e f).symm.toMulEquiv.toMonoidHom
    (nestedLeviStageEquiv e f).symm.toHomeomorph.isLocalHomeomorph

attribute [local instance] nestedLeviStageChartedSpace lieGroup_nestedLeviStage

theorem contMDiff_nestedLeviStageEquiv (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    ContMDiff I_D[f] I_D[f] ∞ (nestedLeviStageEquiv e f) ∧
      ContMDiff I_D[f] I_D[f] ∞ (nestedLeviStageEquiv e f).symm :=
  ⟨TauCeti.Lie.contMDiff_of_continuous_monoidHom
      (nestedLeviStageEquiv e f).toMulEquiv (nestedLeviStageEquiv e f).continuous,
    TauCeti.Lie.contMDiff_of_continuous_monoidHom
      (nestedLeviStageEquiv e f).symm.toMulEquiv (nestedLeviStageEquiv e f).symm.continuous⟩

theorem contMDiff_nestedLeviStageProjection (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    ContMDiff I[e,f] I_D[f] ∞ (nestedLeviStageProjection e f) := by
  apply TauCeti.Lie.contMDiff_of_continuous_monoidHom
  rw [nestedLeviStageProjection_eq e f]
  exact (nestedLeviStageEquiv e f).continuous.comp (continuous_nestedBlockProjection e f)

theorem contMDiff_matrixStageRetraction_nested (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    ContMDiff I_D[f] I_L[e,f] ∞ q[e,f] := by
  have hq : Continuous q[e,f] :=
    (contMDiff_typeAParabolicLeviRetraction n[e,f]).continuous.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  exact TauCeti.Lie.contMDiff_of_continuous_monoidHom q[e,f] hq

theorem contMDiff_nestedLeviStageSecond (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    ContMDiff I_D[f] I[f] ∞ (nestedLeviStageSecond e f) :=
  TauCeti.Lie.contMDiff_of_continuous_monoidHom (nestedLeviStageSecond e f)
    (continuous_snd.comp (nestedLeviStageEquiv e f).symm.continuous)

theorem contMDiff_nestedFineLeviRetraction (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    ContMDiff I[e,f] I_L[e,f] ∞ r[e,f] :=
  (contMDiff_typeAParabolicLeviRetraction n[e,f]).comp (contMDiff_nestedBlockFlagEquiv e f).1

theorem halfModularCharacter_nestedLeviStage (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) (d : D[e,f]) :
    (halfModularCharacter d : ℂˣ) = halfModularCharacter (nestedLeviStageSecond e f d) := by
  obtain ⟨⟨a,h⟩, rfl⟩ := (nestedLeviStageEquiv e f).surjective d
  have hs : nestedLeviStageSecond e f (nestedLeviStageEquiv e f (a,h)) = h := by
    change ((nestedLeviStageEquiv e f).symm (nestedLeviStageEquiv e f (a,h))).2 = h
    rw [ContinuousMulEquiv.symm_apply_apply]
  rw [hs]
  apply Units.ext
  simp only [halfModularCharacter_coe]
  rw [modularCharacter_equiv (nestedLeviStageEquiv e f) (a,h),
    modularCharacter_prod a h, modularCharacter_typeAGeneralLinear_eq_one, one_mul]

theorem normalizedLeviStageCharacter_eq (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C)
    (μ : (ℝ × ℝ) →ₗ[ℝ] ℂ) :
    normalizedParameterCharacter halfModularCharacter ((blockLog f).comp (nestedLeviStageSecond e f)) μ =
      (normalizedParameterCharacter halfModularCharacter (blockLog f) μ).comp
        (nestedLeviStageSecond e f) := by
  apply MonoidHom.ext
  intro d
  change halfModularCharacter d *
      parameterCharacter ((blockLog f).comp (nestedLeviStageSecond e f)) μ d =
    halfModularCharacter (nestedLeviStageSecond e f d) *
      parameterCharacter (blockLog f) μ (nestedLeviStageSecond e f d)
  rw [halfModularCharacter_nestedLeviStage e f d]
  rfl

theorem contMDiff_normalizedLeviStageCharacter (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C)
    (μ : (ℝ × ℝ) →ₗ[ℝ] ℂ) :
    ContMDiff I_D[f] 𝓘(ℝ, ℂ) ∞
      (normalizedParameterCharacter halfModularCharacter ((blockLog f).comp (nestedLeviStageSecond e f)) μ) := by
  rw [normalizedLeviStageCharacter_eq e f μ]
  exact (contMDiff_normalizedBlockCharacter f μ).comp (contMDiff_nestedLeviStageSecond e f)

theorem nestedNormalizedCharacter_stages (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C)
    (ν μ : (ℝ × ℝ) →ₗ[ℝ] ℂ) :
    normalizedParameterCharacter halfModularCharacter (nestedBlockLog e f) (stagedBlockParameter ν μ) =
      (normalizedParameterCharacter halfModularCharacter (blockLog e) ν).comp
        (nestedBlockParabolic e f).subtype *
      (normalizedParameterCharacter halfModularCharacter ((blockLog f).comp
        (nestedLeviStageSecond e f)) μ).comp (nestedLeviStageProjection e f) := by
  rw [normalizedLeviStageCharacter_eq e f μ]
  apply MonoidHom.ext
  intro g
  have hs := DFunLike.congr_fun (nestedLeviStageSecond_projection e f) g
  change nestedLeviStageSecond e f (nestedLeviStageProjection e f g) =
    (nestedBlockProjection e f g).2 at hs
  change _ = normalizedParameterCharacter halfModularCharacter (blockLog e) ν g.val *
    normalizedParameterCharacter halfModularCharacter (blockLog f) μ
      (nestedLeviStageSecond e f (nestedLeviStageProjection e f g))
  rw [hs]
  exact normalizedCharacter_nestedBlock e f ν μ g

/-- The original fine inducing Lie action is the two successive normalized inducing actions. -/
theorem normalizedNestedInducingLieAction_stages
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) (ν μ : (ℝ × ℝ) →ₗ[ℝ] ℂ)
    (σ : (ℂ ⊗[ℝ] GroupLieAlgebra I_L[e,f] L[e,f]) →ₗ⁅ℂ⁆ Module.End ℂ V) :
    normalizedParabolicInducingLieAction (IP := I[e,f]) (IL := I_L[e,f]) (V := V)
      r[e,f] (contMDiff_nestedFineLeviRetraction e f)
      (normalizedParameterCharacter halfModularCharacter (nestedBlockLog e f) (stagedBlockParameter ν μ))
      (contMDiff_normalizedNestedCharacter e f (stagedBlockParameter ν μ)) σ =
    normalizedParabolicInducingLieAction (IP := I[e,f]) (IL := I_D[f]) (V := V)
      (nestedLeviStageProjection e f) (contMDiff_nestedLeviStageProjection e f)
      ((normalizedParameterCharacter halfModularCharacter (blockLog e) ν).comp
        (nestedBlockParabolic e f).subtype)
      ((contMDiff_normalizedBlockCharacter e ν).comp (contMDiff_nestedBlock_inclusion e f))
      (normalizedParabolicInducingLieAction (IP := I_D[f]) (IL := I_L[e,f]) (V := V)
        q[e,f] (contMDiff_matrixStageRetraction_nested e f)
        (normalizedParameterCharacter halfModularCharacter ((blockLog f).comp
          (nestedLeviStageSecond e f)) μ)
        (contMDiff_normalizedLeviStageCharacter e f μ) σ) := by
  have h := normalizedInducingLieAction_comp
    (EP := T[e,f]) (EQ := Matrix A A ℝ × T[f]) (EL := T_L[e,f])
    (nestedLeviStageProjection e f) (contMDiff_nestedLeviStageProjection e f)
    q[e,f] (contMDiff_matrixStageRetraction_nested e f)
    ((normalizedParameterCharacter halfModularCharacter (blockLog e) ν).comp
      (nestedBlockParabolic e f).subtype)
    ((contMDiff_normalizedBlockCharacter e ν).comp (contMDiff_nestedBlock_inclusion e f))
    (normalizedParameterCharacter halfModularCharacter ((blockLog f).comp (nestedLeviStageSecond e f)) μ)
    (contMDiff_normalizedLeviStageCharacter e f μ) σ
  simpa only [nestedLeviStageRetraction_projection e f, ← nestedNormalizedCharacter_stages e f ν μ] using h

end ClassicalFPP.MatrixNormalization
