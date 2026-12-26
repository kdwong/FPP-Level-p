import ClassicalFPP.NestedBlockLieGroup
import ClassicalFPP.WeightedParabolicTangent

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 100000

open Matrix Langlands.RealCoveringGroups
open scoped Matrix.Norms.Operator ContDiff Manifold

namespace ClassicalFPP.MatrixNormalization

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] nestedBlockChartedSpace lieGroup_nestedBlock

variable {J A D B C : Type*} [Fintype J] [LinearOrder J]
  [Fintype A] [LinearOrder A] [Fintype D] [LinearOrder D]
  [Fintype B] [LinearOrder B] [Fintype C] [LinearOrder C]

local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "N[" e "," f "]" => ↥(nestedBlockParabolic (e) (f))
local notation "T[" e "," f "]" => ↥(Matrix.blockTriangularSubalgebra ℝ ℝ
  (fun i ↦ -nestedBlockWeights (e) (f) i))
local notation "S" => ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ))
local notation "I_G" => 𝓘(ℝ, Matrix J J ℝ)
local notation "I_N[" e "," f "]" => 𝓘(ℝ, T[e,f])
local notation "I_K" => 𝓘(ℝ, S)
local notation "j[" e "," f "]" =>
  (cocharacterMatrixStabilizer (B := ℝ) (typeATwoBlockWeights (e))).subtype.comp
    (nestedBlockParabolic (e) (f)).subtype

/-- The original nested subgroup and full orthogonal group span the ambient tangent algebra. -/
theorem surjective_nestedBlockOrthogonal_tangentSum (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    letI : ChartedSpace S K := orthogonalChartedSpaceAll
    Function.Surjective
      ((LieGroups.homLieDifferential (I := I_N[e,f]) (J := I_G) j[e,f]).toLinearMap.coprod
        (LieGroups.homLieDifferential (I := I_K) (J := I_G) (K).subtype).toLinearMap) := by
  classical
  by_cases h : Nonempty J
  · rw [orthogonalChartedSpaceAll, dif_pos h]
    letI := typeAOrthogonalChartedSpace (Classical.choice h)
    letI := lieGroup_typeAOrthogonal (Classical.choice h)
    let E := LieGroups.unitsLieAlgebraEquiv (A := Matrix J J ℝ)
    obtain ⟨EN, hEN⟩ := exists_nestedBlockLieAlgebraEquiv e f
    obtain ⟨EK, hEK⟩ := exists_typeAOrthogonal_matrixLieEquiv (Classical.choice h)
    intro X
    obtain ⟨Y, Z, hYZ⟩ := exists_weightedParabolic_skew_decomposition
      (nestedBlockWeights e f) (E X)
    refine ⟨(EN.symm Y, EK.symm Z), ?_⟩
    apply E.injective
    change E (LieGroups.homLieDifferential (I := I_N[e,f]) (J := I_G) j[e,f] (EN.symm Y) +
      LieGroups.homLieDifferential (I := I_K) (J := I_G) (K).subtype (EK.symm Z)) = E X
    rw [map_add, ← hEN, ← hEK, EN.apply_symm_apply, EK.apply_symm_apply]
    exact hYZ
  · letI : IsEmpty J := not_nonempty_iff.mp h
    intro X
    refine ⟨(0,0), ?_⟩
    apply (LieGroups.unitsLieAlgebraEquiv (A := Matrix J J ℝ)).injective
    exact Subsingleton.elim _ _

end ClassicalFPP.MatrixNormalization
