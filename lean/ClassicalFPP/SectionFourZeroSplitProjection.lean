import ClassicalFPP.SectionFourZeroSplitPair
import ClassicalFPP.SectionFourOriginalLowestCartan

/-! The genuine split-Cartan projection of the original minimal real parabolic. -/

noncomputable section
open Matrix LieAlgebra ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
variable (r : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "Idx" => Fin r ⊕ Fin r
local notation "S" => zeroSplitParabolic r

theorem zeroSplitDiagonal_injective : Function.Injective (zeroSplitDiagonal r) := by
  have hp (i : Fin r) : (0 : ℝ) < r - (i.val : ℝ) :=
    sub_pos.mpr (by exact_mod_cast i.isLt)
  intro i j hij
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      congr 1
      apply Fin.ext
      change (r : ℝ) - i.val = (r : ℝ) - j.val at hij
      exact_mod_cast (by linarith : (i.val : ℝ) = j.val)
    | inr j =>
      change (r : ℝ) - i.val = -((r : ℝ) - j.val) at hij
      have hi := hp i
      have hj := hp j
      exfalso; linarith
  | inr i =>
    cases j with
    | inl j =>
      change -((r : ℝ) - i.val) = (r : ℝ) - j.val at hij
      have hi := hp i
      have hj := hp j
      exfalso; linarith
    | inr j =>
      congr 1
      apply Fin.ext
      change -((r : ℝ) - i.val) = -((r : ℝ) - j.val) at hij
      exact_mod_cast (by linarith : (i.val : ℝ) = j.val)

private theorem triangular_mul_diagonal (X Y : S) (i : Idx) :
    ((symplecticComplexification X.val).val * (symplecticComplexification Y.val).val) i i =
      (symplecticComplexification X.val).val i i * (symplecticComplexification Y.val).val i i := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hji
    by_cases h : zeroSplitDiagonal r i < zeroSplitDiagonal r j
    · rw [(zeroSplitParabolic_mem r X.val).mp X.property i j h, zero_mul]
    · have h' : zeroSplitDiagonal r j < zeroSplitDiagonal r i :=
        lt_of_le_of_ne (le_of_not_gt h) (fun he ↦ hji (zeroSplitDiagonal_injective r he))
      rw [(zeroSplitParabolic_mem r Y.val).mp Y.property j i h', mul_zero]
  · exact fun h ↦ False.elim (h (Finset.mem_univ i))

/-- The split inducing differential is the actual top diagonal of the
original real matrix parabolic. -/
def zeroSplitProjection : S →ₗ⁅ℂ⁆ (Fin r → ℂ) where
  toFun X i := (symplecticComplexification X.val).val (.inl i) (.inl i)
  map_add' X Y := by
    funext i
    change (symplecticComplexification (X.val + Y.val)).val (.inl i) (.inl i) = _
    rw [map_add]
    rfl
  map_smul' z X := by
    funext i
    change (symplecticComplexification (z • X.val)).val (.inl i) (.inl i) = _
    rw [map_smul]
    rfl
  map_lie' := by
    intro X Y
    funext i
    change (symplecticComplexification ⁅X.val, Y.val⁆).val (.inl i) (.inl i) = _
    rw [(symplecticComplexification (I := Fin r)).map_lie]
    change ((symplecticComplexification X.val).val * (symplecticComplexification Y.val).val -
      (symplecticComplexification Y.val).val * (symplecticComplexification X.val).val)
      (.inl i) (.inl i) = _
    rw [Matrix.sub_apply, triangular_mul_diagonal, triangular_mul_diagonal]
    rfl

private def splitDiagonalLieMap : (Fin r → ℂ) →ₗ⁅ℂ⁆ LieAlgebra.Symplectic.sp (Fin r) ℂ where
  toLinearMap := symplecticLevi.toLinearMap.comp
    ({
      toFun := Matrix.diagonal
      map_add' x y := by ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal_apply, hij]
      map_smul' z x := by ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal_apply, hij] } :
        (Fin r → ℂ) →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ)
  map_lie' := by
    intro x y
    change symplecticLevi (Matrix.diagonal ⁅x, y⁆) =
      ⁅symplecticLevi (Matrix.diagonal x), symplecticLevi (Matrix.diagonal y)⁆
    rw [← symplecticLevi.map_lie]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst j; simp [Ring.lie_def, Matrix.diagonal_mul_diagonal]
    · simp [Ring.lie_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, hij]

/-- The split Cartan consists of actual diagonal matrices in the
original symplectic complexification. -/
def zeroSplitCartanEmbedding : (Fin r → ℂ) →ₗ⁅ℂ⁆ S where
  toFun x := ⟨symplecticComplexification.symm (splitDiagonalLieMap r x), by
    rw [zeroSplitParabolic_mem, LieEquiv.apply_symm_apply]
    intro i j hij
    rw [show (splitDiagonalLieMap r x).val = Matrix.diagonal (nativeSignedDiagonal x) from
      symplecticLevi_diagonal_matrix x]
    exact Matrix.diagonal_apply_ne _
      (fun he ↦ (ne_of_lt hij) (congrArg (zeroSplitDiagonal r) he))⟩
  map_add' x y := by
    apply Subtype.ext
    change symplecticComplexification.symm ((splitDiagonalLieMap r) (x + y)) =
      symplecticComplexification.symm ((splitDiagonalLieMap r) x) +
        symplecticComplexification.symm ((splitDiagonalLieMap r) y)
    exact ((symplecticComplexification (I := Fin r)).symm.toLieHom.comp
      (splitDiagonalLieMap r)).map_add x y
  map_smul' z x := by
    apply Subtype.ext
    change symplecticComplexification.symm ((splitDiagonalLieMap r) (z • x)) =
      z • symplecticComplexification.symm ((splitDiagonalLieMap r) x)
    exact ((symplecticComplexification (I := Fin r)).symm.toLieHom.comp
      (splitDiagonalLieMap r)).map_smul z x
  map_lie' := by
    intro x y
    apply Subtype.ext
    change symplecticComplexification.symm ((splitDiagonalLieMap r) ⁅x, y⁆) =
      ⁅symplecticComplexification.symm ((splitDiagonalLieMap r) x),
        symplecticComplexification.symm ((splitDiagonalLieMap r) y)⁆
    exact ((symplecticComplexification (I := Fin r)).symm.toLieHom.comp
      (splitDiagonalLieMap r)).map_lie x y

theorem zeroSplitProjection_embedding (x : Fin r → ℂ) :
    zeroSplitProjection r (zeroSplitCartanEmbedding r x) = x := by
  funext i
  change (symplecticComplexification
    (symplecticComplexification.symm (splitDiagonalLieMap r x))).val (.inl i) (.inl i) = x i
  rw [LieEquiv.apply_symm_apply]
  change (symplecticLevi (Matrix.diagonal x)).val (.inl i) (.inl i) = x i
  change Matrix.diagonal x i i = x i
  simp only [Matrix.diagonal_apply_eq]

theorem zeroSplitProjection_surjective : Function.Surjective (zeroSplitProjection r) :=
  fun x ↦ ⟨zeroSplitCartanEmbedding r x, zeroSplitProjection_embedding r x⟩

end ClassicalFPP.SectionFour
