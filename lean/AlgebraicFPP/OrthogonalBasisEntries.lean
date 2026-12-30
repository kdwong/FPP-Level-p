import AlgebraicFPP.OrthogonalPairedEntries

/-! Both matrices relating the real and the paired coordinates act
separately on every compact plane. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionSix
open CompactFactor

variable (E I F K : Type) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
local notation "opp" => orthogonalCompactOpposite E I F K

private theorem paired_rows {J L : Type} [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
    {o : J → J} {o' : L → L} {A : Matrix J J ℂ} {B : Matrix L L ℂ}
    (hA : PairedEntries o A) (hB : PairedEntries o' B) (c : ℂ) :
    PairedEntries (Sum.map o o') (Matrix.fromBlocks A 0 0 (c • B)) := by
  rintro (i|i) (j|j) he
  · exact (hA i j he).imp (congrArg Sum.inl) (congrArg Sum.inl)
  · exact (he rfl).elim
  · exact (he rfl).elim
  have hb : B i j ≠ 0 := fun h ↦ he (by
    change (c • B) i j = 0
    rw [Matrix.smul_apply,h,smul_zero])
  exact (hB i j hb).imp (congrArg Sum.inr) (congrArg Sum.inr)

theorem compactRowBasis_paired :
    PairedEntries (compactRowOpposite E I) (compactRowBasis E I) := by
  rintro (i|i|i) (j|j|j) h <;>
    simp [compactRowBasis,compactPairBasis,Matrix.fromBlocks,Matrix.one_apply,
      Matrix.smul_apply,compactRowOpposite] at h ⊢ <;>
    by_contra hne <;> simp [hne] at h

theorem orthogonalCompactBasis_paired :
    PairedEntries (opp) (orthogonalCompactBasis E I F K) :=
  paired_rows (compactRowBasis_paired E I) (compactRowBasis_paired F K) (Complex.I)

theorem compactRowBasisInverse_paired :
    PairedEntries (compactRowOpposite E I) (compactRowBasisInverse E I) := by
  rintro (i|i|i) (j|j|j) h <;>
    simp [compactRowBasisInverse,compactPairBasisInverse,Matrix.fromBlocks,Matrix.one_apply,
      Matrix.smul_apply,compactRowOpposite] at h ⊢ <;>
    by_contra hne <;> simp [hne] at h

theorem orthogonalCompactBasisInverse_paired :
    PairedEntries (opp) (orthogonalCompactBasisInverse E I F K) :=
  paired_rows (compactRowBasisInverse_paired E I) (compactRowBasisInverse_paired F K) (-Complex.I)

end ClassicalFPP.SectionSix
