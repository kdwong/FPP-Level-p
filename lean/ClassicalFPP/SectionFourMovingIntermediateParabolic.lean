import ClassicalFPP.SectionFourOrdinaryFactorExponents

/-! The intermediate parabolic for the long operator in the moving sign case. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {r s : ℕ} (hs : 2 * s ≤ r)

local notation "Line" => centralOrdinaryLineIndices (n := r) s
local notation "Idx" => Fin r ⊕ Fin r
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

/-- The intermediate grading reverses the order only within the equal
moving-grade blocks. -/
def splitFlagIntermediate (x d : Fin r → ℝ) : Fin r → ℝ :=
  (1 + 2 * ∑ i, |x i|) • d - x

/-- The signed comparisons of the intermediate flag for any grading
with signed moving values in `{-1, 0, 1}`. -/
theorem splitFlagIntermediate_signed_lt (x d : Fin r → ℝ)
    (hd : ∀ i : Idx, w d i = -1 ∨ w d i = 0 ∨ w d i = 1) (i j : Idx) :
    w (splitFlagIntermediate x d) i < w (splitFlagIntermediate x d) j ↔
      w d i < w d j ∨ w d i = w d j ∧ w x j < w x i := by
  let S : ℝ := ∑ k, |x k|
  let y := splitFlagIntermediate x d
  have hy (k : Idx) : w y k = (1 + 2 * S) * w d k - w x k := by
    rcases k with k | k
    · rfl
    · change -((1 + 2 * S) * d k - x k) = (1 + 2 * S) * (-(d k)) - (-x k)
      ring
  have hbound (k : Idx) : |w x k| ≤ S := by
    have h (k : Fin r) : |x k| ≤ S :=
      Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) ↦ abs_nonneg (x j)) (Finset.mem_univ k)
    rcases k with k | k <;>
      simpa only [OrdinaryInduction.splitDiagonalWeights, Sum.elim_inl, Sum.elim_inr,
        Algebra.algebraMap_self_apply, abs_neg] using h k
  have hstrict (k l : Idx) (hkl : w d k < w d l) : w y k < w y l := by
    have hgap : 1 ≤ w d l - w d k := by
      rcases hd k with hk | hk | hk <;> rcases hd l with hl | hl | hl <;> linarith
    have hpos : 0 ≤ 1 + 2 * S := by linarith [hbound k, abs_nonneg (w x k)]
    have hm := mul_le_mul_of_nonneg_right hgap hpos
    have hk := (abs_le.mp (hbound k)).1
    have hl := (abs_le.mp (hbound l)).2
    rw [hy, hy]
    nlinarith
  change w y i < w y j ↔ _
  rcases lt_trichotomy (w d i) (w d j) with hlt | heq | hgt
  · simp [hlt, hstrict i j hlt]
  · rw [hy, hy, heq]
    simp only [lt_self_iff_false, true_and, false_or, sub_lt_sub_iff_left]
  · simp [not_lt_of_gt hgt, ne_of_gt hgt, not_lt_of_gt (hstrict j i hgt)]

/-- The intermediate flag separates the roots of the moving Levi from
the roots of positive moving degree. -/
theorem splitFlagIntermediate_crossings (x d : Fin r → ℝ)
    (hd : ∀ i : Idx, w d i = -1 ∨ w d i = 0 ∨ w d i = 1)
    (href : ∀ i j : Idx, w d i < w d j → w x i < w x j)
    (i j : Idx) (hij : w x i < w x j) :
    (w (splitFlagIntermediate x d) j < w (splitFlagIntermediate x d) i ↔ w d i = w d j) ∧
    (w (splitFlagIntermediate x d) i < w (splitFlagIntermediate x d) j ↔ w d i < w d j) := by
  have hrev : ¬ w d j < w d i := fun h ↦ (not_lt_of_gt hij) (href j i h)
  constructor
  · rw [splitFlagIntermediate_signed_lt x d hd, or_iff_right hrev, and_iff_left hij]
    exact eq_comm
  · rw [splitFlagIntermediate_signed_lt x d hd]
    simp [not_lt_of_gt hij]

/-- The signed equality classes of the intermediate parabolic agree
with those of a flag refining the moving grading. -/
theorem splitFlagIntermediate_same_blocks (x d : Fin r → ℝ)
    (hd : ∀ i : Idx, w d i = -1 ∨ w d i = 0 ∨ w d i = 1)
    (href : ∀ i j : Idx, w d i < w d j → w x i < w x j) (i j : Idx) :
    w (splitFlagIntermediate x d) i = w (splitFlagIntermediate x d) j ↔ w x i = w x j := by
  constructor
  · intro hy
    have hd' : w d i = w d j := by
      apply le_antisymm <;> apply le_of_not_gt
      · exact fun h ↦ (ne_of_gt ((splitFlagIntermediate_signed_lt x d hd j i).mpr (Or.inl h))) hy
      · exact fun h ↦ (ne_of_lt ((splitFlagIntermediate_signed_lt x d hd i j).mpr (Or.inl h))) hy
    refine le_antisymm (le_of_not_gt ?_) (le_of_not_gt ?_)
    · intro hij
      exact (ne_of_lt ((splitFlagIntermediate_crossings x d hd href j i hij).1.mpr hd'.symm)) hy
    · intro hij
      exact (ne_of_gt ((splitFlagIntermediate_crossings x d hd href i j hij).1.mpr hd')) hy
  · intro hx
    have hd' : w d i = w d j := by
      apply le_antisymm <;> apply le_of_not_gt
      · exact fun h ↦ (ne_of_gt (href j i h)) hx
      · exact fun h ↦ (ne_of_lt (href i j h)) hx
    apply le_antisymm <;> apply le_of_not_gt
    · simpa [hd', hx] using (splitFlagIntermediate_signed_lt x d hd j i).mp
    · simpa [hd', hx] using (splitFlagIntermediate_signed_lt x d hd i j).mp

local notation "d" E => centralMovingLineSplitFunctions hs E

/-- The split row that reverses each flag inside a moving-grading
eigenspace and preserves the order of the moving eigenspaces. -/
def centralMovingIntermediateSplit (x : centralSplitFunctions s hs) (E : Finset Line) :
    centralSplitFunctions s hs :=
  (1 + 2 * ∑ i, |x.val i|) • (d E) - x

private theorem moving_signed_grade (E : Finset Line) (i : Idx) :
    (w (d E).val i = -1) ∨ (w (d E).val i = 0) ∨ (w (d E).val i = 1) := by
  classical
  have h (j : Fin r) : (d E).val j = 0 ∨ (d E).val j = 1 := by
    let P := centralSplitAxis s hs j ∈ E.map ⟨Subtype.val, Subtype.val_injective⟩
    change (if P then (1 : ℝ) else 0) = 0 ∨ (if P then (1 : ℝ) else 0) = 1
    split <;> simp
  rcases i with i | i
  · rcases h i with hi | hi <;> simp [OrdinaryInduction.splitDiagonalWeights, hi]
  · rcases h i with hi | hi <;> simp [OrdinaryInduction.splitDiagonalWeights, hi]

/-- The intermediate split grading orders the moving eigenspaces as
before and reverses each strict comparison inside one eigenspace. -/
theorem centralMovingIntermediate_signed_lt (x : centralSplitFunctions s hs) (E : Finset Line)
    (i j : Idx) :
    w (centralMovingIntermediateSplit hs x E).val i < w (centralMovingIntermediateSplit hs x E).val j ↔
      w (d E).val i < w (d E).val j ∨
        w (d E).val i = w (d E).val j ∧ w x.val j < w x.val i :=
  splitFlagIntermediate_signed_lt x.val (d E).val (moving_signed_grade hs E) i j

/-- Order the blocks by their moving grade and keep the given order inside
each moving eigenspace. This operation allows a plane to start above a
moving line in the ordinary chamber. -/
def centralMovingSortedSplit (x : centralSplitFunctions s hs) (E : Finset Line) :
    centralSplitFunctions s hs :=
  centralMovingIntermediateSplit hs (-x) E

theorem centralMovingSorted_signed_lt (x : centralSplitFunctions s hs) (E : Finset Line)
    (i j : Idx) :
    w (centralMovingSortedSplit hs x E).val i < w (centralMovingSortedSplit hs x E).val j ↔
      w (d E).val i < w (d E).val j ∨
        w (d E).val i = w (d E).val j ∧ w x.val i < w x.val j := by
  have hn (k : Idx) : w (-x).val k = -w x.val k := by
    cases k with
    | inl k => rfl
    | inr k => rfl
  simpa only [centralMovingSortedSplit, hn, neg_lt_neg_iff] using
    centralMovingIntermediate_signed_lt hs (-x) E i j

/-- Sorting keeps the split Levi when the moving grade is constant on
each signed block of the original parabolic. -/
theorem centralMovingSorted_signed_eq (x : centralSplitFunctions s hs) (E : Finset Line)
    (hgrade : ∀ i j : Idx, w x.val i = w x.val j → w (d E).val i = w (d E).val j)
    (i j : Idx) :
    w (centralMovingSortedSplit hs x E).val i = w (centralMovingSortedSplit hs x E).val j ↔
      w x.val i = w x.val j := by
  let y := centralMovingSortedSplit hs x E
  have hlt := centralMovingSorted_signed_lt hs x E
  change w y.val i = w y.val j ↔ w x.val i = w x.val j
  constructor
  · intro he
    have hd : w (d E).val i = w (d E).val j :=
      le_antisymm
        (le_of_not_gt fun h ↦ (ne_of_gt ((hlt j i).mpr (Or.inl h))) he)
        (le_of_not_gt fun h ↦ (ne_of_lt ((hlt i j).mpr (Or.inl h))) he)
    exact le_antisymm
      (le_of_not_gt fun h ↦ (ne_of_gt ((hlt j i).mpr (Or.inr ⟨hd.symm, h⟩))) he)
      (le_of_not_gt fun h ↦ (ne_of_lt ((hlt i j).mpr (Or.inr ⟨hd, h⟩))) he)
  · intro he
    have hd := hgrade i j he
    apply le_antisymm <;> apply le_of_not_gt
    · simpa only [hd, he, lt_self_iff_false, and_false, or_self, iff_false] using hlt j i
    · simpa only [hd, he, lt_self_iff_false, and_false, or_self, iff_false] using hlt i j

/-- The ordinary grading and the intermediate grading have equal signed
eigenspace partitions if the ordinary grading refines the moving flag. -/
theorem centralMovingIntermediate_signed_eq (x : centralSplitFunctions s hs) (E : Finset Line)
    (href : ∀ i j : Idx, w (d E).val i < w (d E).val j → w x.val i < w x.val j)
    (i j : Idx) :
    w (centralMovingIntermediateSplit hs x E).val i = w (centralMovingIntermediateSplit hs x E).val j ↔
      w x.val i = w x.val j := by
  have hy := centralMovingIntermediate_signed_lt hs x E
  constructor
  · intro he
    have hd : w (d E).val i = w (d E).val j := by
      apply le_antisymm
      · exact le_of_not_gt fun hj ↦ (ne_of_gt ((hy j i).mpr (Or.inl hj))) he
      · exact le_of_not_gt fun hi ↦ (ne_of_lt ((hy i j).mpr (Or.inl hi))) he
    apply le_antisymm
    · exact le_of_not_gt fun hx ↦ (ne_of_lt ((hy i j).mpr (Or.inr ⟨hd, hx⟩))) he
    · exact le_of_not_gt fun hx ↦ (ne_of_gt ((hy j i).mpr (Or.inr ⟨hd.symm, hx⟩))) he
  · intro he
    have hd : w (d E).val i = w (d E).val j := by
      apply le_antisymm
      · exact le_of_not_gt fun hj ↦ (ne_of_gt (href j i hj)) he
      · exact le_of_not_gt fun hi ↦ (ne_of_lt (href i j hi)) he
    apply le_antisymm
    · exact le_of_not_gt fun hz ↦ by
        have := (hy j i).mp hz
        simp [hd, he] at this
    · exact le_of_not_gt fun hz ↦ by
        have := (hy i j).mp hz
        simp [hd, he] at this

/-- The two parabolics have the same block-diagonal Levi, as Lie
subalgebras in the original mixed symplectic frame. -/
theorem centralMovingIntermediate_levi_eq (x : centralSplitFunctions s hs) (E : Finset Line)
    (href : ∀ i j : Idx, w (d E).val i < w (d E).val j → w x.val i < w x.val j) :
    lemma47SplitLeviMatrixLie (S := ℂ) (centralMovingIntermediateSplit hs x E).val =
      lemma47SplitLeviMatrixLie (S := ℂ) x.val := by
  ext X
  rw [mem_lemma47SplitLeviMatrixLie, mem_lemma47SplitLeviMatrixLie]
  exact ⟨fun h i j hij ↦ h i j (fun he ↦ hij ((centralMovingIntermediate_signed_eq hs x E href i j).mp he)),
    fun h i j hij ↦ h i j (fun he ↦ hij ((centralMovingIntermediate_signed_eq hs x E href i j).mpr he))⟩

private theorem mem_realSplitFlag_inf_opposite (x : Fin r → ℝ)
    (A : Matrix.symplecticGroup (Fin r) ℝ) :
    A ∈ centralRealSplitFlagParabolic hs x ⊓ centralRealSplitFlagParabolic hs (fun i ↦ -x i) ↔
      ∀ i j, w x i ≠ w x j →
        (((centralRealCartanChange s hs)⁻¹).val * A.val * (centralRealCartanChange s hs).val) i j = 0 := by
  have hn (i : Idx) : w (fun j ↦ -x j) i = -(w x i) := by cases i <;> rfl
  rw [Subgroup.mem_inf, centralRealSplitFlagParabolic_mem, centralRealSplitFlagParabolic_mem]
  simp only [hn, neg_neg]
  constructor
  · rintro ⟨h, h'⟩ i j hij
    rcases lt_or_gt_of_ne hij with hij | hij
    · exact h (i := i) (j := j) (neg_lt_neg hij)
    · exact h' (i := i) (j := j) hij
  · intro h
    exact ⟨fun {i j} hij ↦ h i j (ne_of_lt (neg_lt_neg_iff.mp hij)),
      fun {i j} hij ↦ h i j (ne_of_gt hij)⟩

/-- The signed block partition determines the whole real Levi of the flag. -/
theorem centralRealSplitFlagLevi_eq_of_signed_eq (x y : Fin r → ℝ)
    (hxy : ∀ i j : Idx, w y i = w y j ↔ w x i = w x j) :
    centralRealSplitFlagParabolic hs y ⊓ centralRealSplitFlagParabolic hs (-y) =
      centralRealSplitFlagParabolic hs x ⊓ centralRealSplitFlagParabolic hs (-x) := by
  ext A
  refine (mem_realSplitFlag_inf_opposite hs y A).trans
    (Iff.trans ?_ (mem_realSplitFlag_inf_opposite hs x A).symm)
  exact ⟨fun h i j hij ↦ h i j (fun he ↦ hij ((hxy i j).mp he)),
    fun h i j hij ↦ h i j (fun he ↦ hij ((hxy i j).mpr he))⟩

/-- The intermediate parabolic and the original parabolic contain the
same real block-diagonal Levi subgroup, including its components. -/
theorem centralMovingIntermediate_realLevi_eq (x : centralSplitFunctions s hs) (E : Finset Line)
    (href : ∀ i j : Idx, w (d E).val i < w (d E).val j → w x.val i < w x.val j) :
    let y := centralMovingIntermediateSplit hs x E
    centralRealSplitFlagParabolic hs y.val ⊓ centralRealSplitFlagParabolic hs (fun i ↦ -y.val i) =
      centralRealSplitFlagParabolic hs x.val ⊓ centralRealSplitFlagParabolic hs (fun i ↦ -x.val i) := by
  intro y
  exact centralRealSplitFlagLevi_eq_of_signed_eq hs x.val y.val
    (centralMovingIntermediate_signed_eq hs x E href)

/-- The Knapp--Stein cocycle for associated real parabolics factors the
long operator through the constructed intermediate flag. The family `A`
is evaluated on a common compact realization at a regular parameter,
with the target flag as its first argument.

The hypothesis `hKS` is Knapp--Stein, Theorem 8.4, for the real
block-diagonal Levi subgroups of the indicated flags. -/
theorem centralMovingLong_factor_of_knappStein
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (x : centralSplitFunctions s hs) (E : Finset Line)
    (href : ∀ i j : Idx, w (d E).val i < w (d E).val j → w x.val i < w x.val j)
    (A : (Fin r → ℝ) → (Fin r → ℝ) → V →ₗ[ℂ] V)
    (hKS : ∀ x₁ x₂ x₃ : Fin r → ℝ,
      (centralRealSplitFlagParabolic hs x₂ ⊓ centralRealSplitFlagParabolic hs (-x₂) =
        centralRealSplitFlagParabolic hs x₁ ⊓ centralRealSplitFlagParabolic hs (-x₁)) →
      (centralRealSplitFlagParabolic hs x₃ ⊓ centralRealSplitFlagParabolic hs (-x₃) =
        centralRealSplitFlagParabolic hs x₁ ⊓ centralRealSplitFlagParabolic hs (-x₁)) →
      A x₃ x₁ = (A x₃ x₂).comp (A x₂ x₁)) :
    let y := centralMovingIntermediateSplit hs x E
    A (-x.val) x.val = (A (-x.val) y.val).comp (A y.val x.val) := by
  intro y
  apply hKS
  · exact centralMovingIntermediate_realLevi_eq hs x E href
  · rw [neg_neg, inf_comm]

/-- The Knapp--Stein composition law inserts the sorting maps on the
source and on the opposite flag. The two middle maps factor through the
parabolic determined by the moving grade. -/
theorem centralMovingLong_factor_through_sorted_flags
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (x : centralSplitFunctions s hs) (E : Finset Line)
    (hgrade : ∀ i j : Idx, w x.val i = w x.val j → w (d E).val i = w (d E).val j)
    (A : (Fin r → ℝ) → (Fin r → ℝ) → V →ₗ[ℂ] V)
    (hKS : ∀ x₁ x₂ x₃ : Fin r → ℝ,
      (centralRealSplitFlagParabolic hs x₂ ⊓ centralRealSplitFlagParabolic hs (-x₂) =
        centralRealSplitFlagParabolic hs x₁ ⊓ centralRealSplitFlagParabolic hs (-x₁)) →
      (centralRealSplitFlagParabolic hs x₃ ⊓ centralRealSplitFlagParabolic hs (-x₃) =
        centralRealSplitFlagParabolic hs x₁ ⊓ centralRealSplitFlagParabolic hs (-x₁)) →
      A x₃ x₁ = (A x₃ x₂).comp (A x₂ x₁)) :
    let z := centralMovingSortedSplit hs x E
    let y := centralMovingIntermediateSplit hs z E
    A (-x.val) x.val =
      (A (-x.val) (-z.val)).comp (((A (-z.val) y.val).comp (A y.val z.val)).comp (A z.val x.val)) := by
  intro z y
  have hz := centralRealSplitFlagLevi_eq_of_signed_eq hs x.val z.val
    (centralMovingSorted_signed_eq hs x E hgrade)
  have hneg (u : Fin r → ℝ) :
      centralRealSplitFlagParabolic hs (-u) ⊓ centralRealSplitFlagParabolic hs (-(-u)) =
        centralRealSplitFlagParabolic hs u ⊓ centralRealSplitFlagParabolic hs (-u) := by
    rw [neg_neg, inf_comm]
  have h₁ := hKS x.val z.val (-z.val) hz ((hneg z.val).trans hz)
  have h₂ := hKS x.val (-z.val) (-x.val) ((hneg z.val).trans hz) (hneg x.val)
  have h₃ : A (-z.val) z.val = (A (-z.val) y.val).comp (A y.val z.val) :=
    centralMovingLong_factor_of_knappStein hs z E
      (fun i j hij ↦ (centralMovingSorted_signed_lt hs x E i j).mpr (Or.inl hij)) A hKS
  rw [h₂, h₁, h₃]

/-- Each root that is positive for the ordinary flag is reversed in
exactly one of the two steps to the opposite flag. The first step
crosses the roots of the moving Levi, and the second crosses the roots
with strictly positive moving grade. -/
theorem centralMovingIntermediate_crossings (x : centralSplitFunctions s hs) (E : Finset Line)
    (href : ∀ i j : Idx, w (d E).val i < w (d E).val j → w x.val i < w x.val j)
    (i j : Idx) (hij : w x.val i < w x.val j) :
    let y := centralMovingIntermediateSplit hs x E
    (w y.val j < w y.val i ↔ w (d E).val i = w (d E).val j) ∧
    (w y.val i < w y.val j ↔ w (d E).val i < w (d E).val j) := by
  have hd : ¬ w (d E).val j < w (d E).val i := fun h ↦ (not_lt_of_gt hij) (href j i h)
  constructor
  · rw [centralMovingIntermediate_signed_lt, or_iff_right hd, and_iff_left hij]
    exact eq_comm
  · rw [centralMovingIntermediate_signed_lt]
    simp [not_lt_of_gt hij]

end ClassicalFPP.SectionFour
