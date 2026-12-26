import ClassicalFPP.NestedCompactStages
import ClassicalFPP.NestedLeviInducingStages

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 100000

open Matrix Langlands.RealCoveringGroups ClassicalFPP.NormalizedParabolic
open scoped Matrix.Norms.Operator ContDiff Manifold

namespace ClassicalFPP.MatrixNormalization

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] nestedBlockCompactChartedSpace lieGroup_nestedBlockCompact
  nestedLeviStageChartedSpace lieGroup_nestedLeviStage
  locallyCompactSpace_nestedLeviStage secondCountableTopology_nestedLeviStage
  locallyCompactSpace_typeAParabolic secondCountableTopology_typeAGeneralLinear

private local instance compactStageParabolicSecondCountable
    {I : Type*} [Fintype I] [LinearOrder I] (m : I → ℤ) :
    SecondCountableTopology (cocharacterMatrixStabilizer (B := ℝ) m) :=
  TopologicalSpace.Subtype.secondCountableTopology _

variable {J A D B C : Type*} [Fintype J] [LinearOrder J]
  [Fintype A] [LinearOrder A] [Fintype D] [LinearOrder D]
  [Fintype B] [LinearOrder B] [Fintype C] [LinearOrder C]

local notation "m[" e "]" => typeATwoBlockWeights (e)
local notation "n[" e "," f "]" => nestedBlockWeights (e) (f)
local notation "L[" e "]" => typeAParabolicLeviSubgroup m[e]
local notation "K[" X "]" => typeAGeneralLinearOrthogonalSubgroup (X)
local notation "M[" e "]" => ((K[J]).comap (L[e]).subtype)
local notation "D[" e "," f "]" => matrixParabolicInLevi m[e] n[e,f]
local notation "C[" e "," f "]" => ↥(D[e,f] ⊓ M[e])
local notation "S[" X "]" => ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so (X) ℝ))
local notation "T[" f "]" => ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -typeATwoBlockWeights (f) i))
local notation "I_C" => 𝓘(ℝ, S[A] × (S[B] × S[C]))
local notation "I_D[" f "]" => 𝓘(ℝ, Matrix A A ℝ × T[f])
local notation "c[" e "," f "]" => Subgroup.inclusion
  (show D[e,f] ⊓ M[e] ≤ D[e,f] from inf_le_left)

/-- The original fine compact atlas on the actual intermediate compact intersection. -/
@[instance_reducible]
def nestedLeviCompactChartedSpace (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    ChartedSpace (S[A] × (S[B] × S[C])) C[e,f] :=
  localHomeomorphPullbackChartedSpace (V := S[A] × (S[B] × S[C]))
    (nestedLeviCompactEquiv e f).symm.toHomeomorph.isLocalHomeomorph

theorem lieGroup_nestedLeviCompact (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    letI : ChartedSpace (S[A] × (S[B] × S[C])) C[e,f] := nestedLeviCompactChartedSpace e f
    LieGroup I_C ∞ C[e,f] := by
  letI := nestedLeviCompactChartedSpace e f
  exact localHomeomorphPullback_lieGroup (V := S[A] × (S[B] × S[C]))
    (nestedLeviCompactEquiv e f).symm.toMulEquiv.toMonoidHom
    (nestedLeviCompactEquiv e f).symm.toHomeomorph.isLocalHomeomorph

attribute [local instance] nestedLeviCompactChartedSpace lieGroup_nestedLeviCompact

theorem compactSpace_nestedLeviCompact (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    CompactSpace C[e,f] := by
  letI := compactSpace_nestedBlockCompact e f
  exact (nestedLeviCompactEquiv e f).surjective.compactSpace (nestedLeviCompactEquiv e f).continuous

theorem contMDiff_nestedLeviCompactMaps (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    ContMDiff I_C I_C ∞ (nestedLeviCompactEquiv e f) ∧
      ContMDiff I_C I_C ∞ (nestedLeviCompactEquiv e f).symm ∧
      ContMDiff I_C I_D[f] ∞ c[e,f] := by
  refine ⟨?_, ?_, ?_⟩
  · apply TauCeti.Lie.contMDiff_of_continuous_monoidHom (I := I_C) (I' := I_C)
      (nestedLeviCompactEquiv e f).toMulEquiv
    exact (nestedLeviCompactEquiv e f).continuous
  · apply TauCeti.Lie.contMDiff_of_continuous_monoidHom (I := I_C) (I' := I_C)
      (nestedLeviCompactEquiv e f).symm.toMulEquiv
    exact (nestedLeviCompactEquiv e f).symm.continuous
  · apply TauCeti.Lie.contMDiff_of_continuous_monoidHom (I := I_C) (I' := I_D[f]) c[e,f]
    exact continuous_subtype_val.subtype_mk _

theorem nestedLeviCompactEquiv_blocks (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C)
    (q : K[A] × ↥(cocharacterMatrixStabilizer (B := ℝ) (typeATwoBlockWeights f) ⊓ K[D])) :
    c[e,f] (nestedLeviCompactEquiv e f (nestedBlockCompactEquiv e f q)) =
      nestedLeviStageEquiv e f (q.1.val, ⟨q.2.val, q.2.property.1⟩) := rfl

/-- The canonical intermediate normalized character is trivial on its actual compact intersection. -/
theorem normalizedLeviStageCharacter_comp_compact_eq_one (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C)
    (μ : (ℝ × ℝ) →ₗ[ℝ] ℂ) :
    (normalizedParameterCharacter halfModularCharacter
      ((blockLog f).comp (nestedLeviStageSecond e f)) μ).comp c[e,f] = 1 := by
  apply MonoidHom.ext
  intro c
  obtain ⟨d, rfl⟩ := (nestedLeviCompactEquiv e f).surjective c
  obtain ⟨q, rfl⟩ := (nestedBlockCompactEquiv e f).surjective d
  change normalizedParameterCharacter halfModularCharacter
    ((blockLog f).comp (nestedLeviStageSecond e f)) μ
      (c[e,f] (nestedLeviCompactEquiv e f (nestedBlockCompactEquiv e f q))) = 1
  rw [nestedLeviCompactEquiv_blocks e f q, normalizedLeviStageCharacter_eq e f μ]
  have hs : nestedLeviStageSecond e f
      (nestedLeviStageEquiv e f (q.1.val, ⟨q.2.val, q.2.property.1⟩)) =
      ⟨q.2.val, q.2.property.1⟩ := by
    change ((nestedLeviStageEquiv e f).symm
      (nestedLeviStageEquiv e f (q.1.val, ⟨q.2.val, q.2.property.1⟩))).2 = _
    rw [ContinuousMulEquiv.symm_apply_apply]
  change normalizedParameterCharacter halfModularCharacter (blockLog f) μ
    (nestedLeviStageSecond e f _) = 1
  rw [hs]
  exact DFunLike.congr_fun (normalizedCharacter_comp_compact_eq_one f μ) q.2

end ClassicalFPP.MatrixNormalization
