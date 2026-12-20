import ClassicalFPP.SectionFourLemma47ParabolicTangent
import ClassicalFPP.SectionFourLemma47SplitDeterminantParameter
import ClassicalFPP.SectionFourOriginalCompactTangentComparison

/-! Real and complex tangents for the split parabolic and its compact realization. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (c : Fin n → ℝ)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp

/-- The tangent of the real split parabolic lies in the original
complexified split parabolic under the real inclusion. -/
def lemma47SplitRealParabolicTangent
    (Y : lemma47SplitParabolicMatrixLie (S := ℝ) c) : lemma47OriginalSplitParabolicLie n c := by
  refine ⟨(1 : ℂ) ⊗ₜ[ℝ] Y.val, ?_⟩
  change symplecticComplexification ((1 : ℂ) ⊗ₜ[ℝ] Y.val) ∈ lemma47SplitParabolicMatrixLie (S := ℂ) c
  rw [symplecticComplexification_tmul, one_smul]
  intro i j hij
  change algebraMap ℝ ℂ (Y.val.val i j) = 0
  have hY : Y.val.val.BlockTriangular (fun i ↦ -OrdinaryInduction.splitDiagonalWeights (R := ℝ) c i) :=
    Y.property
  rw [hY hij, map_zero]

/-- The Levi projection on the original complexified tangent restricts
to the real split Levi projection. -/
theorem lemma47SplitRealParabolicTangent_projection
    (Y : lemma47SplitParabolicMatrixLie (S := ℝ) c) :
    (lemma47OriginalSplitLeviProjection n c (lemma47SplitRealParabolicTangent c Y)).val =
      (1 : ℂ) ⊗ₜ[ℝ] (lemma47SplitLeviProjection c Y).val := by
  let e := symplecticComplexification (I := Fin n)
  apply e.injective
  let Z : lemma47SplitParabolicMatrixLie (S := ℂ) c :=
    ⟨e ((1 : ℂ) ⊗ₜ[ℝ] Y.val), (lemma47SplitRealParabolicTangent c Y).property⟩
  change e (e.symm (lemma47SplitLeviProjection c Z).val) =
    e ((1 : ℂ) ⊗ₜ[ℝ] (lemma47SplitLeviProjection c Y).val)
  rw [e.apply_symm_apply, symplecticComplexification_tmul, one_smul]
  apply Subtype.ext
  ext i j
  change (if OrdinaryInduction.splitDiagonalWeights (R := ℝ) c i =
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) c j then Z.val.val i j else 0) =
    algebraMap ℝ ℂ (if OrdinaryInduction.splitDiagonalWeights (R := ℝ) c i =
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) c j then Y.val.val i j else 0)
  have hz : Z.val = symplecticRealInclusion Y.val := by
    change symplecticComplexification ((1 : ℂ) ⊗ₜ[ℝ] Y.val) = _
    rw [symplecticComplexification_tmul, one_smul]
  rw [hz]
  split <;> simp [symplecticRealInclusion]

/-- On the real split parabolic, the parameter differential is the
weighted sum of the real Levi block traces. -/
theorem lemma47SplitRealParabolicTangent_parameter
    {J : Type} [Fintype J] (a : J → ℝ) (t : J → ℂ)
    (Y : lemma47SplitParabolicMatrixLie (S := ℝ) c) :
    (lemma47SplitDeterminantParameters c a t).differential
      (lemma47SplitRealParabolicTangent c Y) =
      ∑ j, t j * ∑ i : lemma47SplitFibre c (a j),
        ((lemma47SplitLeviProjection c Y).val.val i.val i.val : ℂ) := by
  rw [lemma47SplitDeterminantParameters_differential]
  have h := congrArg (symplecticComplexification (I := Fin n))
    (lemma47SplitRealParabolicTangent_projection c Y)
  rw [symplecticComplexification_tmul, one_smul] at h
  apply Finset.sum_congr rfl
  intro j _
  change t j * ∑ i : lemma47SplitFibre c (a j),
      (symplecticComplexification
        (lemma47OriginalSplitLeviProjection n c (lemma47SplitRealParabolicTangent c Y)).val).val
          i.val i.val = _
  rw [h]
  rfl

/-- The actual analytic compact tangent and the real split parabolic
span the ambient real symplectic Lie algebra. -/
theorem lemma47Split_real_tangent_coprod_surjective :
    Function.Surjective
      ((lemma47SplitParabolicMatrixLie (S := ℝ) c).incl.toLinearMap.coprod
        (originalCompactRealTangent n)) := by
  apply originalCompactRealTangent_coprod_surjective
  intro Y
  obtain ⟨A, B, hA, hB, h⟩ := lemma47_parabolic_compact_matrix_span c Y
  have hB' : B ∈ (originalSymplecticCartanPair n).kReal := by
    apply (mem_fixedLieSubalgebra _ _).mpr
    apply Subtype.ext
    change -B.val.transpose = B.val
    rw [hB, neg_neg]
  exact ⟨(⟨A, hA⟩, ⟨B, hB'⟩), h⟩

end ClassicalFPP.SectionFour
