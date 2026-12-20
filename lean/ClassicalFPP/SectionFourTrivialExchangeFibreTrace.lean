import ClassicalFPP.SectionFourTrivialExchangeLieBlock
import ClassicalFPP.SectionFourLemma47SplitDeterminantParameter
import ClassicalFPP.SectionFourTrivialAssociatedParameters

/-! Determinant differentials of signed matrix blocks of an exchange wall. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Matrix TensorProduct BigOperators
set_option autoImplicit false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n r : ℕ} {I : Type} [Fintype I] [DecidableEq I]
  (e : Fin r ⊕ I ≃ Fin n) (ε : Fin n → Bool) (x : Fin n → ℝ)

local notation "M" => Matrix (Fin r) (Fin r) ℂ
local notation "Ax" => Fin n ⊕ Fin n
local notation "A" => symplecticComplexification (I := Fin n)
local notation "σ" => exchangeSignedAxes ε
local notation:max "exchangeAxis" i:arg => e (Sum.inl i)
local notation:max "axisPos" i:arg => σ (Sum.inl (exchangeAxis i))
local notation "J" => signedExchangeSymplecticLieBlock e ε
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "p" => lemma47OriginalSplitParabolicLie n x

/-- A signed matrix block contributes opposite diagonal terms to its
two paired signed fibres. The original grading need not be compatible
with the parabolic containing the matrix. -/
theorem signedExchange_sum_fibreEntries (c : ℝ) (Y : M) :
    (∑ i : lemma47SplitFibre x c, (A (J Y)).val i.val i.val) =
      (∑ i : Fin r, if w x (axisPos i) = c then Y i i else 0) -
        (∑ i : Fin r, if -(w x (axisPos i)) = c then Y i i else 0) := by
  classical
  let fibre : Ax → Prop := fun i ↦ w x i = c
  let diagonal : Ax → ℂ := fun i ↦ (A (J Y)).val i i
  let U := Finset.univ.filter fibre
  have hU (i : Ax) : i ∈ U ↔ fibre i := by simp [U]
  have hsum : (∑ i : {i : Ax // fibre i}, diagonal i.val) =
      ∑ i : Ax, if fibre i then diagonal i else 0 := by
    calc
      _ = ∑ i ∈ U, diagonal i := (Finset.sum_subtype U hU diagonal).symm
      _ = _ := by simp only [U, Finset.sum_filter]
  change (∑ i : {i : Ax // fibre i}, diagonal i.val) = _
  rw [hsum]
  change (∑ i : Ax, if w x i = c then (A (J Y)).val i i else 0) = _
  rw [← (σ).sum_comp (fun i : Ax ↦ if w x i = c then (A (J Y)).val i i else 0)]
  simp only [signedExchangeSymplecticLieBlock_entry, exchangeAxisSign_sq, one_mul]
  rw [Fintype.sum_sum_type,
    ← e.sum_comp (fun i : Fin n ↦ if w x (σ (.inl i)) = c then
      (symplecticLeviMatrix (exchangeBlockMatrix e Y)) (.inl i) (.inl i) else 0),
    ← e.sum_comp (fun i : Fin n ↦ if w x (σ (.inr i)) = c then
      (symplecticLeviMatrix (exchangeBlockMatrix e Y)) (.inr i) (.inr i) else 0),
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hneg (i : Fin r) : w x (σ (.inr (exchangeAxis i))) = -(w x (axisPos i)) := by
    cases hε : ε (exchangeAxis i) <;> simp [exchangeSignedAxes, OrdinaryInduction.splitDiagonalWeights, hε]
  simp only [hneg, symplecticLeviMatrix, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂,
    Matrix.neg_apply, Matrix.transpose_apply, exchangeBlockMatrix, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.zero_apply, neg_zero, ite_self,
    Finset.sum_const_zero, add_zero, sub_eq_add_neg]
  rw [← Finset.sum_neg_distrib]
  simp only [neg_ite, neg_zero]

/-- On a positive fine eigenspace the determinant differential of an
active matrix is the sum of the active diagonal entries on that fibre. -/
theorem signedExchange_fineFibreTrace (c : ℝ) (hc : 0 < c)
    (hpos : ∀ i : Fin r, 0 < w x (axisPos i)) (Y : M) (hY : J Y ∈ p) :
    lemma47SplitFibreTrace x c (lemma47OriginalSplitLeviProjection n x ⟨J Y, hY⟩) =
      ∑ i : Fin r, if w x (axisPos i) = c then Y i i else 0 := by
  let X : p := ⟨J Y, hY⟩
  rw [lemma47SplitProjectedFibreTrace_eq_sum x c X, signedExchange_sum_fibreEntries]
  have hzero (i : Fin r) : -(w x (axisPos i)) ≠ c := by linarith [hpos i]
  simp only [hzero, if_false, Finset.sum_const_zero, sub_zero]

/-- Pullback of the continuous character is a sum of the determinant
characters on the prescribed active fine fibres. -/
theorem signedExchange_detParameter (Y : M) (hY : J Y ∈ p) (hpos : ∀ i : Fin r, 0 < w x (axisPos i))
    {B : Type} [Fintype B] (c : B → ℝ) (hc : ∀ k, 0 < c k) (t : B → ℂ) :
    (lemma47SplitDeterminantParameters x c t).differential ⟨J Y, hY⟩ =
      ∑ i : Fin r, (∑ k : B, if w x (axisPos i) = c k then t k else 0) * Y i i := by
  classical
  rw [lemma47SplitDeterminantParameters_differential]
  simp only [signedExchange_fineFibreTrace e ε x _ (hc _) hpos Y hY, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : w x (axisPos i) = c k <;> simp [h]

/-- The character of the original inducing coefficient on an associated
fine parabolic restricts to the signed diagonal parameters of the
active exchange. -/
theorem signedExchange_associatedDetParameter
    {m R l b : ℕ} (f : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R l b) ≃ Fin n)
    (g : Lemma47SplitBlock R l b → ℝ) (t : Lemma47SplitBlock R l b → ℂ)
    (y : Fin n → ℝ) (Y : M) (hY : J Y ∈ lemma47OriginalSplitParabolicLie n y)
    (hx : x = lemma47SplitAxis (@lemma47SplitBlockAxes R l b) f g)
    (hp : ∀ i j : Ax, w y i = w y j ↔ w x i = w x j) :
    (lemma47AssociatedDeterminantParameters f y t).differential ⟨J Y, hY⟩ =
      ∑ i : Fin r, (∑ j, ((if w x (axisPos i) = g j then t j else 0) -
        (if -(w x (axisPos i)) = g j then t j else 0))) * Y i i := by
  classical
  subst x
  rw [lemma47AssociatedDeterminantParameters_differential f g y t ⟨J Y, hY⟩ hp]
  simp only [signedExchange_sum_fibreEntries, mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp only [sub_mul, mul_ite, ite_mul, mul_zero, zero_mul]

/-- The original positive fibres attach the same determinant parameter
to any representative axis, with its sign reversed on the paired axis. -/
theorem signedDeterminantFibreSum {B : Type*} [Fintype B] (c : B → ℝ)
    (hpos : ∀ j, 0 < c j) (hinj : Function.Injective c)
    (t : B → ℂ) (j₀ : B) (rev : Bool) :
    let d := if rev then -c j₀ else c j₀
    (∑ j, ((if d = c j then t j else 0) - (if -d = c j then t j else 0))) =
      if rev then -t j₀ else t j₀ := by
  classical
  intro d
  have hn (j : B) : -c j₀ ≠ c j := by linarith [hpos j₀, hpos j]
  have hsum : (∑ j, if c j₀ = c j then t j else 0) = t j₀ := by
    simp only [hinj.eq_iff, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  cases rev <;> simp [d, hn, hsum, Finset.sum_sub_distrib]

end ClassicalFPP.SectionFour
