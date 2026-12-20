import ClassicalFPP.SectionFourTrivialCoarsenedLevi
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticOrthogonalComplexAction

/-! Compact sign changes of the original real split flag. -/

noncomputable section

open Matrix Langlands.RealCoveringGroups

set_option autoImplicit false
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

variable {A : Type} [Fintype A] [DecidableEq A] (ε : A → Bool)

local notation "S" => Matrix.diagonal (fun i : A ↦ if ε i then (1 : ℝ) else 0)
local notation "C" => Matrix.diagonal (fun i : A ↦ if ε i then (0 : ℝ) else 1)
local notation "swt" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

/-- The compact quarter turn on each indicated symplectic coordinate plane. -/
def splitFlagSignChangeMatrix : Matrix (A ⊕ A) (A ⊕ A) ℝ :=
  Matrix.fromBlocks C (-S) S C

private theorem signChangeMatrix_transpose_mul :
    (splitFlagSignChangeMatrix ε).transpose * splitFlagSignChangeMatrix ε = 1 := by
  classical
  simp only [splitFlagSignChangeMatrix, Matrix.fromBlocks_transpose,
    Matrix.diagonal_transpose, Matrix.transpose_neg, Matrix.fromBlocks_multiply]
  have hdiag : C * C + S * S = 1 := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      cases hε : ε i <;> simp [hε]
    · simp [hij]
  have hcomm : C * S = S * C := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun _ ↦ mul_comm _ _)
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, hdiag, hcomm]
  rw [add_comm (S * S) (C * C), hdiag]
  simp only [neg_add_cancel, Matrix.fromBlocks_one]

private theorem signChangeMatrix_commute_J : Commute (splitFlagSignChangeMatrix ε) (Matrix.J A ℝ) := by
  change Matrix.fromBlocks C (-S) S C * Matrix.fromBlocks 0 (-1) 1 0 =
    Matrix.fromBlocks 0 (-1) 1 0 * Matrix.fromBlocks C (-S) S C
  simp [Matrix.fromBlocks_multiply]

/-- The same quarter turns belong to the original real symplectic group. -/
def splitFlagSignChange : Matrix.symplecticGroup A ℝ :=
  ⟨splitFlagSignChangeMatrix ε, SymplecticGroup.mem_iff'.mpr (by
    rw [mul_assoc, ← (signChangeMatrix_commute_J ε).eq, ← mul_assoc,
      signChangeMatrix_transpose_mul, one_mul])⟩

theorem splitFlagSignChange_orthogonal :
    (splitFlagSignChange ε).val ∈ Matrix.orthogonalGroup (A ⊕ A) ℝ :=
  (Matrix.mem_orthogonalGroup_iff' _ _).mpr (signChangeMatrix_transpose_mul ε)

/-- Quarter turns on disjoint coordinate families give the quarter
turn on their union. -/
theorem splitFlagSignChange_disjoint (δ : A → Bool) (h : ∀ i, ε i = true → δ i = false) :
    splitFlagSignChange ε * splitFlagSignChange δ =
      splitFlagSignChange (fun i ↦ ε i || δ i) := by
  apply Subtype.ext
  change splitFlagSignChangeMatrix ε * splitFlagSignChangeMatrix δ =
    splitFlagSignChangeMatrix (fun i ↦ ε i || δ i)
  simp only [splitFlagSignChangeMatrix,Matrix.fromBlocks_multiply,Matrix.neg_mul,Matrix.mul_neg,
    neg_neg,Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_add, ← Matrix.diagonal_sub,
    ← Matrix.diagonal_neg, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  ext (i | i) (j | j) <;> by_cases hij : i = j
  all_goals
    first
    | subst j
      cases hε : ε i <;> cases hδ : δ i <;> simp_all
    | simp [Matrix.diagonal_apply_ne _ hij]

/-- Conjugation by the quarter turns changes precisely the indicated
signs of the split diagonal. -/
theorem splitFlagSignChange_diagonal (x : A → ℝ) :
    (splitFlagSignChange ε).val * Matrix.diagonal (swt x) =
      Matrix.diagonal (swt (fun i ↦ if ε i then -x i else x i)) * (splitFlagSignChange ε).val := by
  ext (i | i) (j | j) <;> rw [Matrix.mul_diagonal, Matrix.diagonal_mul] <;>
    by_cases h : i = j
  all_goals
    first
    | subst j
      cases hε : ε i <;> simp [splitFlagSignChange, splitFlagSignChangeMatrix,
        OrdinaryInduction.splitDiagonalWeights, Matrix.fromBlocks, hε]
    | simp [splitFlagSignChange, splitFlagSignChangeMatrix,
        OrdinaryInduction.splitDiagonalWeights, Matrix.fromBlocks, h]

/-- A signed split diagonal is conjugate by compact quarter turns to the
split diagonal with all coordinates replaced by their absolute values. -/
theorem splitFlagSignChange_conjugates_diagonal (x : A → ℝ) :
    let q := splitFlagSignChange (fun i ↦ decide (x i < 0))
    q.val * Matrix.diagonal (swt x) * q⁻¹.val =
      Matrix.diagonal (swt (fun i ↦ |x i|)) := by
  intro q
  have hx : (fun i ↦ if (decide (x i < 0) : Bool) then -x i else x i) = fun i ↦ |x i| := by
    funext i
    by_cases hi : x i < 0
    · simp [hi, abs_of_neg hi]
    · simp [hi, abs_of_nonneg (not_lt.mp hi)]
  have h := splitFlagSignChange_diagonal (fun i ↦ decide (x i < 0)) x
  rw [hx] at h
  change q.val * Matrix.diagonal (swt x) = Matrix.diagonal (swt (fun i ↦ |x i|)) * q.val at h
  have hq : q.val * q⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel q)
  rw [h, mul_assoc, hq, mul_one]

private def symplecticMatrixConjugation (q : Matrix.symplecticGroup A ℝ) :
    Matrix (A ⊕ A) (A ⊕ A) ℝ ≃* Matrix (A ⊕ A) (A ⊕ A) ℝ := by
  have hl : q⁻¹.val * q.val = 1 := congrArg Subtype.val (inv_mul_cancel q)
  have hr : q.val * q⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel q)
  refine
    { toFun := fun X ↦ q.val * X * q⁻¹.val
      invFun := fun X ↦ q⁻¹.val * X * q.val
      left_inv := ?_
      right_inv := ?_
      map_mul' := ?_ }
  · intro X
    change q⁻¹.val * (q.val * X * q⁻¹.val) * q.val = X
    calc
      _ = (q⁻¹.val * q.val) * X * (q⁻¹.val * q.val) := by simp only [mul_assoc]
      _ = X := by rw [hl, one_mul, mul_one]
  · intro X
    change q.val * (q⁻¹.val * X * q.val) * q⁻¹.val = X
    calc
      _ = (q.val * q⁻¹.val) * X * (q.val * q⁻¹.val) := by simp only [mul_assoc]
      _ = X := by rw [hr, one_mul, mul_one]
  · intro X Y
    change q.val * (X * Y) * q⁻¹.val = (q.val * X * q⁻¹.val) * (q.val * Y * q⁻¹.val)
    calc
      _ = q.val * (X * (q⁻¹.val * q.val) * Y) * q⁻¹.val := by rw [hl, mul_one]
      _ = _ := by simp only [mul_assoc]

/-- Conjugation by the compact quarter turns identifies the real split
Levi of a signed diagonal with the Levi of its absolute-value diagonal. -/
theorem splitFlagSignChange_conjugation_mem_levi (x : A → ℝ) (g : Matrix.symplecticGroup A ℝ) :
    let q := splitFlagSignChange (fun i ↦ decide (x i < 0))
    let y := fun i ↦ |x i|
    MulAut.conj q g ∈ symplecticSplitFlagParabolic y ⊓ symplecticSplitFlagParabolic (-y) ↔
      g ∈ symplecticSplitFlagParabolic x ⊓ symplecticSplitFlagParabolic (-x) := by
  intro q y
  rw [mem_symplecticSplitFlagLevi_iff_commute, mem_symplecticSplitFlagLevi_iff_commute]
  let F := symplecticMatrixConjugation q
  have hy : F (Matrix.diagonal (swt x)) = Matrix.diagonal (swt y) :=
    splitFlagSignChange_conjugates_diagonal x
  rw [← hy]
  change Commute (F g.val) (F (Matrix.diagonal (swt x))) ↔ Commute g.val (Matrix.diagonal (swt x))
  rw [Commute, Commute, SemiconjBy, SemiconjBy, ← map_mul, ← map_mul, F.injective.eq_iff]

/-- The same compact conjugation identifies the intersections of the
two split Levis with the original maximal compact subgroup. -/
theorem splitFlagSignChange_conjugation_mem_compactLevi (x : A → ℝ) (g : Matrix.symplecticGroup A ℝ) :
    let q := splitFlagSignChange (fun i ↦ decide (x i < 0))
    let y := fun i ↦ |x i|
    let K := symplecticOrthogonalSubgroup A
    MulAut.conj q g ∈ K ⊓ (symplecticSplitFlagParabolic y ⊓ symplecticSplitFlagParabolic (-y)) ↔
      g ∈ K ⊓ (symplecticSplitFlagParabolic x ⊓ symplecticSplitFlagParabolic (-x)) := by
  intro q y K
  have hq : q ∈ K := splitFlagSignChange_orthogonal _
  have hk : MulAut.conj q g ∈ K ↔ g ∈ K := by
    constructor
    · intro h
      have h' := K.mul_mem (K.inv_mem hq) (K.mul_mem h hq)
      simpa [MulAut.conj_apply, mul_assoc] using h'
    · intro h
      rw [MulAut.conj_apply]
      exact K.mul_mem (K.mul_mem hq h) (K.inv_mem hq)
  exact and_congr hk (splitFlagSignChange_conjugation_mem_levi x g)

end ClassicalFPP.SectionFour
