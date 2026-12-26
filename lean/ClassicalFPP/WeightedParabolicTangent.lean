import ClassicalFPP.TypeAOrthogonalAllCharts
import ClassicalFPP.RetainedTypeAParabolicLieGroup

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

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "Mat" => Matrix J J ℝ
local notation "P[" m "]" => cocharacterMatrixStabilizer (B := ℝ) (m)
local notation "T[" m "]" => ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -(m) i))
local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "S" => ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ))
local notation "I_G" => 𝓘(ℝ, Mat)
local notation "I_P[" m "]" => 𝓘(ℝ, T[m])
local notation "I_K" => 𝓘(ℝ, S)

private def weightedSkew (m : J → ℤ) (X : Mat) : Mat :=
  fun i j ↦ if m i < m j then X i j else if m j < m i then -X j i else 0

private theorem weightedSkew_mem (m : J → ℤ) (X : Mat) :
    weightedSkew m X ∈ LieAlgebra.Orthogonal.so J ℝ := by
  apply (LieAlgebra.Orthogonal.mem_so _ _ _).mpr
  ext i j
  rcases lt_trichotomy (m i) (m j) with h | h | h
  · simp [weightedSkew, h, not_lt_of_gt h]
  · simp [weightedSkew, h]
  · simp [weightedSkew, h, not_lt_of_gt h]

/-- Every original matrix is a sum of a weighted parabolic matrix and a skew matrix. -/
theorem exists_weightedParabolic_skew_decomposition (m : J → ℤ) (X : Mat) :
    ∃ (Y : T[m]) (Z : LieAlgebra.Orthogonal.so J ℝ), (Y : Mat) + (Z : Mat) = X := by
  let Z : LieAlgebra.Orthogonal.so J ℝ := ⟨weightedSkew m X, weightedSkew_mem m X⟩
  have hp : X - (Z : Mat) ∈ Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -m i) := by
    intro i j hij
    have h : m i < m j := neg_lt_neg_iff.mp hij
    simp [Z, weightedSkew, h]
  exact ⟨⟨X - (Z : Mat), hp⟩, Z, sub_add_cancel _ _⟩

/-- The original parabolic and full orthogonal tangent images span for every weight function. -/
theorem surjective_weightedParabolicOrthogonal_tangentSum (m : J → ℤ) :
    letI : ChartedSpace T[m] P[m] := typeAParabolicChartedSpace m
    letI : ChartedSpace S K := orthogonalChartedSpaceAll
    Function.Surjective
      ((mfderiv I_P[m] I_G ((P[m]).subtype : P[m] → GL J ℝ) 1).coprod
        (mfderiv I_K I_G ((K).subtype : K → GL J ℝ) 1)) := by
  classical
  by_cases h : Nonempty J
  · rw [orthogonalChartedSpaceAll, dif_pos h]
    letI := typeAParabolicChartedSpace m
    letI := lieGroup_typeAParabolic m
    letI := typeAOrthogonalChartedSpace (Classical.choice h)
    letI := lieGroup_typeAOrthogonal (Classical.choice h)
    letI : CompleteSpace T[m] := FiniteDimensional.complete ℝ _
    let dp := LieGroups.homLieHom (P[m]).subtype
      (contMDiff_typeAParabolic_typeAParabolicLevi_subtype m).1
    let dk := LieGroups.homLieHom (K).subtype
      (contMDiff_typeAOrthogonal_subtype (Classical.choice h))
    let E := LieGroups.unitsLieAlgebraEquiv (A := Mat)
    obtain ⟨EP, hEP⟩ := exists_typeAParabolicLieAlgebraEquiv m
    obtain ⟨EK, hEK⟩ := exists_typeAOrthogonal_matrixLieEquiv (Classical.choice h)
    have hp (Y : GroupLieAlgebra I_P[m] P[m]) : E (dp Y) = (EP Y : Mat) := (hEP Y).symm
    have hk (Z : GroupLieAlgebra I_K K) : E (dk Z) = (EK Z : Mat) := (hEK Z).symm
    change Function.Surjective (dp.toLinearMap.coprod dk.toLinearMap)
    intro X
    obtain ⟨Y, Z, hYZ⟩ := exists_weightedParabolic_skew_decomposition m (E X)
    refine ⟨(EP.symm Y, EK.symm Z), ?_⟩
    apply E.injective
    change E (dp (EP.symm Y) + dk (EK.symm Z)) = E X
    rw [map_add, hp, hk, EP.apply_symm_apply, EK.apply_symm_apply]
    exact hYZ
  · letI : IsEmpty J := not_nonempty_iff.mp h
    intro X
    refine ⟨(0,0), ?_⟩
    apply (LieGroups.unitsLieAlgebraEquiv (A := Mat)).injective
    exact Subsingleton.elim _ _

end ClassicalFPP.MatrixNormalization
