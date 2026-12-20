import ClassicalFPP.SectionFourLemma47CompactProduct
import ClassicalFPP.SectionFourOriginalCartanPair
import ClassicalFPP.MatrixDiagonalCentralizerSupport

/-! The symplectic Lie algebra is the sum of the split parabolic and
the compact Lie algebra for the enlarged real parabolic. -/

noncomputable section

open Matrix Langlands.RealCoveringGroups LieAlgebra
open scoped TensorProduct BigOperators

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {I S : Type*} [Fintype I] [DecidableEq I] [CommRing S]

local notation "M" => Matrix (I ⊕ I) (I ⊕ I) S
local notation "𝔰𝔭" => LieAlgebra.Symplectic.sp I S

/-- The block conditions for the symplectic Lie algebra over a commutative ring. -/
theorem fromBlocks_mem_sp (A B C D : Matrix I I S) :
    Matrix.fromBlocks A B C D ∈ 𝔰𝔭 ↔ D = -A.transpose ∧ B.transpose = B ∧ C.transpose = C := by
  change Matrix.fromBlocks A B C D ∈ skewAdjointMatricesLieSubalgebra (Matrix.J I S) ↔ _
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change (Matrix.fromBlocks A B C D).transpose * Matrix.J I S =
    Matrix.J I S * -(Matrix.fromBlocks A B C D) ↔ _
  simp only [Matrix.J, fromBlocks_transpose, fromBlocks_neg, fromBlocks_multiply,
    zero_mul, mul_zero, mul_one, one_mul, add_zero, zero_add, neg_zero, neg_mul, mul_neg, neg_neg,
    fromBlocks_inj, neg_inj]
  constructor
  · rintro ⟨hC, hD, _, hB⟩
    exact ⟨hD.symm, hB, hC⟩
  · rintro ⟨rfl, hB, hC⟩
    exact ⟨hC, rfl, by simp, hB⟩

private theorem transpose_mem_sp (X : 𝔰𝔭) : X.val.transpose ∈ 𝔰𝔭 := by
  have h := X.property
  rw [← Matrix.fromBlocks_toBlocks X.val, fromBlocks_mem_sp] at h
  rw [← Matrix.fromBlocks_toBlocks X.val, Matrix.fromBlocks_transpose, fromBlocks_mem_sp]
  exact ⟨by rw [h.1, Matrix.transpose_neg], by rw [Matrix.transpose_transpose, h.2.2],
    by rw [Matrix.transpose_transpose, h.2.1]⟩

private def splitMatrixPart (d : I → ℝ) (p : ℝ → ℝ → Prop)
    [∀ a b, Decidable (p a b)] (X : M) : M :=
  fun i j ↦ if p (OrdinaryInduction.splitDiagonalWeights (R := ℝ) d i)
    (OrdinaryInduction.splitDiagonalWeights (R := ℝ) d j) then X i j else 0

private theorem splitMatrixPart_symplectic (d : I → ℝ) (p : ℝ → ℝ → Prop)
    [∀ a b, Decidable (p a b)] (hp : ∀ a b, p (-b) (-a) ↔ p a b) (X : 𝔰𝔭) :
    splitMatrixPart d p X.val ∈ 𝔰𝔭 := by
  classical
  let Y := splitMatrixPart d p X.val
  have hX := X.property
  rw [← Matrix.fromBlocks_toBlocks X.val, fromBlocks_mem_sp] at hX
  change Y ∈ 𝔰𝔭
  rw [← Matrix.fromBlocks_toBlocks Y, fromBlocks_mem_sp]
  have hD (i j : I) : X.val (.inr i) (.inr j) = -X.val (.inl j) (.inl i) :=
    congrArg (fun A : Matrix I I S ↦ A i j) hX.1
  have hB (i j : I) : X.val (.inl j) (.inr i) = X.val (.inl i) (.inr j) :=
    congrArg (fun A : Matrix I I S ↦ A i j) hX.2.1
  have hC (i j : I) : X.val (.inr j) (.inl i) = X.val (.inr i) (.inl j) :=
    congrArg (fun A : Matrix I I S ↦ A i j) hX.2.2
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    change Y (.inr i) (.inr j) = -Y (.inl j) (.inl i)
    simp only [Y, splitMatrixPart, OrdinaryInduction.splitDiagonalWeights, Sum.elim_inr,
      Sum.elim_inl, Algebra.algebraMap_self_apply, hD i j]
    by_cases h : p (d j) (d i) <;> simp [hp, h]
  · ext i j
    change Y (.inl j) (.inr i) = Y (.inl i) (.inr j)
    simp only [Y, splitMatrixPart, OrdinaryInduction.splitDiagonalWeights, Sum.elim_inr,
      Sum.elim_inl, Algebra.algebraMap_self_apply, hB i j]
    exact if_congr (by simpa only [neg_neg] using hp (d i) (-d j)) rfl rfl
  · ext i j
    change Y (.inr j) (.inl i) = Y (.inr i) (.inl j)
    simp only [Y, splitMatrixPart, OrdinaryInduction.splitDiagonalWeights, Sum.elim_inr,
      Sum.elim_inl, Algebra.algebraMap_self_apply, hC i j]
    exact if_congr (by simpa only [neg_neg] using hp (-d i) (d j)) rfl rfl

local notation "wt" d => OrdinaryInduction.splitDiagonalWeights (R := ℝ) d

/-- The finite set of differences of eigenvalues of a split diagonal
in the defining representation. -/
def lemma47MatrixSplitDegrees (d : I → ℝ) : Finset ℝ :=
  Finset.univ.image (fun ij : (I ⊕ I) × (I ⊕ I) ↦ (wt d) ij.1 - (wt d) ij.2)

omit [DecidableEq I] in
theorem lemma47MatrixSplitDegrees_mem (d : I → ℝ) (i j : I ⊕ I) :
    (wt d) i - (wt d) j ∈ lemma47MatrixSplitDegrees d :=
  Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩

/-- The component of a symplectic matrix of a given adjoint split
degree. -/
def lemma47MatrixSplitComponent (d : I → ℝ) (r : ℝ) (X : 𝔰𝔭) : 𝔰𝔭 :=
  ⟨splitMatrixPart d (fun a b ↦ a - b = r) X.val,
    splitMatrixPart_symplectic d (fun a b ↦ a - b = r)
      (fun _ _ ↦ by constructor <;> intro h <;> linarith) X⟩

@[simp] theorem lemma47MatrixSplitComponent_apply (d : I → ℝ) (r : ℝ) (X : 𝔰𝔭)
    (i j : I ⊕ I) :
    (lemma47MatrixSplitComponent d r X).val i j =
      if (wt d) i - (wt d) j = r then X.val i j else 0 := rfl

/-- A symplectic matrix is the sum of its components for the split
diagonal. -/
theorem lemma47MatrixSplitComponent_sum (d : I → ℝ) (X : 𝔰𝔭) :
    (∑ r ∈ lemma47MatrixSplitDegrees d, lemma47MatrixSplitComponent d r X) = X := by
  apply Subtype.ext
  change (LieAlgebra.Symplectic.sp I S).incl (∑ r ∈ lemma47MatrixSplitDegrees d,
    lemma47MatrixSplitComponent d r X) = X.val
  rw [map_sum]
  ext i j
  change (∑ r ∈ lemma47MatrixSplitDegrees d, (lemma47MatrixSplitComponent d r X).val) i j =
    X.val i j
  simp only [Matrix.sum_apply, lemma47MatrixSplitComponent_apply]
  rw [Finset.sum_eq_single ((wt d) i - (wt d) j)]
  · rw [if_pos rfl]
  · intro r _ hr
    rw [if_neg hr.symm]
  · intro h
    exact (h (lemma47MatrixSplitDegrees_mem d i j)).elim

/-- Every symplectic matrix in the Lie algebra is the sum of a
matrix preserving the split flag and a skew-symmetric symplectic
matrix. This holds for repeated and zero split values. -/
theorem lemma47_parabolic_compact_matrix_span
    (d : I → ℝ) (X : 𝔰𝔭) :
    ∃ Y Z : 𝔰𝔭,
      Y.val.BlockTriangular (fun i ↦ -OrdinaryInduction.splitDiagonalWeights (R := ℝ) d i) ∧
      Z.val.transpose = -Z.val ∧ Y + Z = X := by
  let Y : 𝔰𝔭 := ⟨splitMatrixPart d (· < ·) X.val,
    splitMatrixPart_symplectic d (· < ·) (fun _ _ ↦ neg_lt_neg_iff) X⟩
  let Z : 𝔰𝔭 := Y - ⟨Y.val.transpose, transpose_mem_sp Y⟩
  refine ⟨X - Z, Z, ?_, ?_, sub_add_cancel _ _⟩
  · intro i j hij
    have h := neg_lt_neg_iff.mp hij
    change X.val i j - (splitMatrixPart d (· < ·) X.val i j -
      splitMatrixPart d (· < ·) X.val j i) = 0
    simp [splitMatrixPart, h, not_lt_of_gt h]
  · change (Y.val - Y.val.transpose).transpose = -(Y.val - Y.val.transpose)
    rw [Matrix.transpose_sub, Matrix.transpose_transpose, neg_sub]

/-- The sum of the original real split parabolic and compact tangents. -/
theorem lemma47_real_parabolic_compact_tangent_span
    (d : I → ℝ) (X : LieAlgebra.Symplectic.sp I ℝ) :
    ∃ Y Z : LieAlgebra.Symplectic.sp I ℝ,
      Y.val.BlockTriangular (fun i ↦ -OrdinaryInduction.splitDiagonalWeights (R := ℝ) d i) ∧
      Z.val.transpose = -Z.val ∧ Y + Z = X :=
  lemma47_parabolic_compact_matrix_span d X

/-- The symplectic Lie subalgebra preserving the flag of the split diagonal. -/
def lemma47SplitParabolicMatrixLie (d : I → ℝ) : LieSubalgebra S 𝔰𝔭 := by
  let T := Matrix.blockTriangularSubalgebra S S
    (fun i : I ⊕ I ↦ -OrdinaryInduction.splitDiagonalWeights (R := ℝ) d i)
  refine
    { carrier := {X | X.val ∈ T}
      add_mem' := fun hX hY ↦ T.add_mem hX hY
      zero_mem' := T.zero_mem
      smul_mem' := fun c _ hX ↦ T.smul_mem hX c
      lie_mem' := ?_ }
  intro X Y hX hY
  change X.val * Y.val - Y.val * X.val ∈ T
  exact T.sub_mem (T.mul_mem hX hY) (T.mul_mem hY hX)

/-- The Levi Lie algebra of the split flag parabolic consists of the
symplectic matrices preserving every split eigenspace. -/
def lemma47SplitLeviMatrixLie (d : I → ℝ) : LieSubalgebra S 𝔰𝔭 :=
  lemma47SplitParabolicMatrixLie d ⊓ lemma47SplitParabolicMatrixLie (fun i ↦ -d i)

omit [Fintype I] [DecidableEq I] in
private theorem splitNegatedWeight (d : I → ℝ) (i : I ⊕ I) :
    OrdinaryInduction.splitDiagonalWeights (R := ℝ) (fun i ↦ -d i) i =
      -OrdinaryInduction.splitDiagonalWeights (R := ℝ) d i := by
  cases i <;> rfl

theorem mem_lemma47SplitLeviMatrixLie (d : I → ℝ) (X : 𝔰𝔭) :
    X ∈ lemma47SplitLeviMatrixLie d ↔
      ∀ i j, OrdinaryInduction.splitDiagonalWeights (R := ℝ) d i ≠
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) d j → X.val i j = 0 := by
  let w := OrdinaryInduction.splitDiagonalWeights (R := ℝ) d
  let v := OrdinaryInduction.splitDiagonalWeights (R := ℝ) (fun i ↦ -d i)
  have hv : ∀ i, v i = -w i := splitNegatedWeight d
  change X.val.BlockTriangular (fun i ↦ -w i) ∧
    X.val.BlockTriangular (fun i ↦ -v i) ↔ _
  constructor
  · rintro ⟨hp, hq⟩ i j (hij : w i ≠ w j)
    rcases lt_or_gt_of_ne hij with h | h
    · exact hp (i := i) (j := j) (neg_lt_neg h)
    · apply hq (i := i) (j := j)
      change -v j < -v i
      simpa only [hv, neg_neg] using h
  · intro h
    refine ⟨fun {i j} hij ↦ h i j (fun he ↦ ?_),
      fun {i j} hij ↦ h i j (fun he ↦ ?_)⟩
    · change -w j < -w i at hij
      rw [show w i = w j from he] at hij
      exact (lt_irrefl _ hij)
    · change -v j < -v i at hij
      rw [hv, hv, neg_neg, neg_neg, show w i = w j from he] at hij
      exact (lt_irrefl _ hij)

omit [DecidableEq I] in
private theorem splitMatrixPart_eq_mul (d : I → ℝ) (X Y : M)
    (hX : X.BlockTriangular (fun i ↦ -OrdinaryInduction.splitDiagonalWeights (R := ℝ) d i))
    (hY : Y.BlockTriangular (fun i ↦ -OrdinaryInduction.splitDiagonalWeights (R := ℝ) d i)) :
    splitMatrixPart d (· = ·) (X * Y) =
      splitMatrixPart d (· = ·) X * splitMatrixPart d (· = ·) Y := by
  let w := OrdinaryInduction.splitDiagonalWeights (R := ℝ) d
  ext i j
  change (if w i = w j then (X * Y) i j else 0) =
    (splitMatrixPart d (· = ·) X * splitMatrixPart d (· = ·) Y) i j
  by_cases hij : w i = w j
  · rw [if_pos hij, Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    change X i k * Y k j = (if w i = w k then X i k else 0) *
      (if w k = w j then Y k j else 0)
    by_cases hik : w i = w k
    · rw [if_pos hik, if_pos (hik.symm.trans hij)]
    · rw [if_neg hik, zero_mul]
      rcases lt_or_gt_of_ne hik with hk | hk
      · rw [hX (i := i) (j := k) (neg_lt_neg hk), zero_mul]
      · have hjk : w k < w j := hk.trans_eq hij
        rw [hY (i := k) (j := j) (neg_lt_neg hjk), mul_zero]
  · rw [if_neg hij, Matrix.mul_apply]
    symm
    apply Finset.sum_eq_zero
    intro k _
    change (if w i = w k then X i k else 0) * (if w k = w j then Y k j else 0) = 0
    by_cases hik : w i = w k
    · rw [if_neg (fun h ↦ hij (hik.trans h)), mul_zero]
    · rw [if_neg hik, zero_mul]

/-- The Lie algebra projection from the split flag parabolic onto its
Levi retains the entries between equal split eigenvalues. -/
def lemma47SplitLeviProjection (d : I → ℝ) :
    lemma47SplitParabolicMatrixLie (S := S) d →ₗ⁅S⁆ lemma47SplitLeviMatrixLie (S := S) d where
  toFun X :=
    let Y : 𝔰𝔭 := ⟨splitMatrixPart d (· = ·) X.val.val, splitMatrixPart_symplectic d (· = ·)
      (fun _ _ ↦ neg_inj.trans eq_comm) X.val⟩
    ⟨Y, (mem_lemma47SplitLeviMatrixLie d Y).mpr (fun _ _ h ↦ if_neg h)⟩
  map_add' X Y := by
    apply Subtype.ext
    apply Subtype.ext
    ext i j
    change (if _ then X.val.val i j + Y.val.val i j else 0) =
      splitMatrixPart d (· = ·) X.val.val i j + splitMatrixPart d (· = ·) Y.val.val i j
    simp only [splitMatrixPart]
    split <;> simp_all
  map_smul' c X := by
    apply Subtype.ext
    apply Subtype.ext
    ext i j
    change splitMatrixPart d (· = ·) (c • X.val.val) i j =
      c * splitMatrixPart d (· = ·) X.val.val i j
    simp only [splitMatrixPart, Matrix.smul_apply, smul_eq_mul]
    split <;> simp_all
  map_lie' {X Y} := by
    apply Subtype.ext
    apply Subtype.ext
    have hX : X.val.val.BlockTriangular (fun i ↦ -OrdinaryInduction.splitDiagonalWeights
      (R := ℝ) d i) := X.property
    have hY : Y.val.val.BlockTriangular (fun i ↦ -OrdinaryInduction.splitDiagonalWeights
      (R := ℝ) d i) := Y.property
    change splitMatrixPart d (· = ·) (X.val.val * Y.val.val - Y.val.val * X.val.val) =
      splitMatrixPart d (· = ·) X.val.val * splitMatrixPart d (· = ·) Y.val.val -
      splitMatrixPart d (· = ·) Y.val.val * splitMatrixPart d (· = ·) X.val.val
    rw [← splitMatrixPart_eq_mul d _ _ hX hY, ← splitMatrixPart_eq_mul d _ _ hY hX]
    ext i j
    simp only [splitMatrixPart, Matrix.sub_apply]
    split <;> simp_all

theorem lemma47SplitLeviProjection_retraction (d : I → ℝ)
    (X : lemma47SplitLeviMatrixLie (S := S) d) :
    lemma47SplitLeviProjection d ⟨X.val, X.property.1⟩ = X := by
  have h := (mem_lemma47SplitLeviMatrixLie d X.val).mp X.property
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  change splitMatrixPart d (· = ·) X.val.val i j = X.val.val i j
  unfold splitMatrixPart
  split
  · rfl
  · exact (h i j ‹_›).symm

/-- On the parabolic, the kernel of the Levi projection consists of
the matrices that strictly increase the split eigenvalue. -/
theorem lemma47SplitLeviProjection_ker (d : I → ℝ)
    (X : lemma47SplitParabolicMatrixLie (S := S) d) :
    lemma47SplitLeviProjection d X = 0 ↔
      ∀ i j, (OrdinaryInduction.splitDiagonalWeights (R := ℝ) d i ≤
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) d j) → X.val.val i j = 0 := by
  let w := OrdinaryInduction.splitDiagonalWeights (R := ℝ) d
  constructor
  · intro h i j hij
    rcases hij.lt_or_eq with hlt | heq
    · have hX : X.val.val.BlockTriangular (fun i ↦ -w i) := X.property
      exact hX (neg_lt_neg hlt)
    · have hX := congrArg (fun Y : lemma47SplitLeviMatrixLie (S := S) d ↦ Y.val.val i j) h
      change (if w i = w j then X.val.val i j else 0) = 0 at hX
      change w i = w j at heq
      exact (if_pos heq).symm.trans hX
  · intro h
    apply Subtype.ext
    apply Subtype.ext
    ext i j
    change (if w i = w j then X.val.val i j else 0) = 0
    split
    · exact h i j (le_of_eq ‹_›)
    · rfl

/-- Coarsening the signed order enlarges the split flag parabolic. -/
theorem lemma47SplitParabolic_le_of_signed_order (d c : I → ℝ)
    (h : ∀ i j, OrdinaryInduction.splitDiagonalWeights (R := ℝ) c i <
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) c j →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) d i <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) d j) :
    lemma47SplitParabolicMatrixLie (S := S) d ≤ lemma47SplitParabolicMatrixLie (S := S) c := by
  intro X hX i j hij
  exact hX (neg_lt_neg (h i j (neg_lt_neg_iff.mp hij)))

/-- The finer symplectic parabolic is the inverse image of its
intersection with the coarser Levi under the coarse Levi projection. -/
theorem lemma47SplitLeviProjection_mem_fine_iff (d c : I → ℝ)
    (h : ∀ i j, OrdinaryInduction.splitDiagonalWeights (R := ℝ) c i <
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) c j →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) d i <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) d j)
    (X : lemma47SplitParabolicMatrixLie (S := S) c) :
    (lemma47SplitLeviProjection c X).val ∈ lemma47SplitParabolicMatrixLie (S := S) d ↔
      X.val ∈ lemma47SplitParabolicMatrixLie (S := S) d := by
  let w := OrdinaryInduction.splitDiagonalWeights (R := ℝ) c
  let w' := OrdinaryInduction.splitDiagonalWeights (R := ℝ) d
  change (splitMatrixPart c (· = ·) X.val.val).BlockTriangular (fun i ↦ -w' i) ↔
    X.val.val.BlockTriangular (fun i ↦ -w' i)
  constructor
  · intro hp i j hij
    by_cases he : w i = w j
    · have heq := hp (i := i) (j := j) hij
      change (if w i = w j then X.val.val i j else 0) = 0 at heq
      rwa [if_pos he] at heq
    · have hn : ¬ w j < w i := fun hn ↦ (not_lt_of_gt (neg_lt_neg_iff.mp hij)) (h j i hn)
      have hlt : w i < w j := lt_of_le_of_ne (le_of_not_gt hn) he
      exact X.property (i := i) (j := j) (neg_lt_neg hlt)
  · intro hp i j hij
    change (if w i = w j then X.val.val i j else 0) = 0
    split
    · exact hp hij
    · rfl

/-- Restricting first to the coarse diagonal blocks and then to the
fine diagonal blocks gives the original fine Levi projection. -/
theorem lemma47SplitLeviProjection_nested (d c : I → ℝ)
    (h : ∀ i j, OrdinaryInduction.splitDiagonalWeights (R := ℝ) c i <
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) c j →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) d i <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) d j)
    (X : lemma47SplitParabolicMatrixLie (S := S) d) :
    let Y := LieSubalgebra.inclusion (lemma47SplitParabolic_le_of_signed_order d c h) X
    let proj := lemma47SplitLeviProjection c Y
    lemma47SplitLeviProjection d ⟨proj.val, (lemma47SplitLeviProjection_mem_fine_iff d c h Y).mpr X.property⟩ =
      lemma47SplitLeviProjection d X := by
  intro Y proj
  let w := OrdinaryInduction.splitDiagonalWeights (R := ℝ) c
  let w' := OrdinaryInduction.splitDiagonalWeights (R := ℝ) d
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  change (if w' i = w' j then (if w i = w j then X.val.val i j else 0) else 0) =
    (if w' i = w' j then X.val.val i j else 0)
  by_cases he : w' i = w' j
  · have hc : w i = w j := le_antisymm
      (le_of_not_gt fun hij ↦ (ne_of_lt (h j i hij)) he.symm)
      (le_of_not_gt fun hij ↦ (ne_of_lt (h i j hij)) he)
    simp only [if_pos he, if_pos hc]
  · simp only [if_neg he]

/-- The symplectic Lie subalgebra of skew-symmetric matrices. Over the
complex numbers it is the complexification of the real compact tangent. -/
def lemma47CompactMatrixLie : LieSubalgebra S 𝔰𝔭 :=
  (skewAdjointMatricesLieSubalgebra (1 : M)).comap (LieAlgebra.Symplectic.sp I S).incl

@[simp] theorem mem_lemma47CompactMatrixLie (X : 𝔰𝔭) :
    X ∈ lemma47CompactMatrixLie ↔ X.val.transpose = -X.val := by
  change X.val ∈ skewAdjointMatricesLieSubalgebra (1 : M) ↔ _
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change X.val.transpose * 1 = 1 * -X.val ↔ _
  rw [mul_one, one_mul]

/-- A compact tangent belonging to the split parabolic is already in
the Levi Lie algebra. -/
theorem lemma47_parabolic_inf_compact_le_levi (d : I → ℝ) :
    lemma47SplitParabolicMatrixLie (S := S) d ⊓ lemma47CompactMatrixLie ≤
      lemma47SplitLeviMatrixLie d := by
  intro X hX
  obtain ⟨hp, hk⟩ := hX
  have ht := (mem_lemma47CompactMatrixLie X).mp hk
  have hp' : X.val.BlockTriangular
      (fun i ↦ -OrdinaryInduction.splitDiagonalWeights (R := ℝ) d i) := hp
  apply (mem_lemma47SplitLeviMatrixLie d X).mpr
  intro i j h
  rcases lt_or_gt_of_ne h with hij | hij
  · exact hp' (neg_lt_neg hij)
  · have hz : X.val j i = 0 := hp' (neg_lt_neg hij)
    have he : X.val j i = -X.val i j :=
      congrArg (fun Y : M ↦ Y i j) ht
    exact neg_eq_zero.mp (he.symm.trans hz)

/-- When viewed in the original matrix algebra, the Levi Lie algebra
is the centralizer of the split diagonal. -/
theorem lemma47SplitLeviMatrixLie_iff_commute [Algebra ℝ S] (d : I → ℝ) (X : 𝔰𝔭) :
    X ∈ lemma47SplitLeviMatrixLie d ↔
      Commute X.val (Matrix.diagonal (fun i ↦ algebraMap ℝ S
        (OrdinaryInduction.splitDiagonalWeights (R := ℝ) d i))) :=
  (mem_lemma47SplitLeviMatrixLie d X).trans
    (commute_realDiagonal_iff_support _ X.val).symm

/-- The parabolic and compact Lie subalgebras span the symplectic Lie
algebra over both the real and the complex numbers. -/
theorem lemma47_parabolic_sup_compact_eq_top (d : I → ℝ) :
    (lemma47SplitParabolicMatrixLie (S := S) d).toSubmodule ⊔
      (lemma47CompactMatrixLie (I := I) (S := S)).toSubmodule = ⊤ := by
  apply top_unique
  intro X _
  obtain ⟨Y, Z, hY, hZ, h⟩ := lemma47_parabolic_compact_matrix_span d X
  exact Submodule.mem_sup.mpr ⟨Y, hY, Z, (mem_lemma47CompactMatrixLie Z).mpr hZ, h⟩

/-- The matrix parabolic pulled back to the original complexified
symplectic Lie algebra. -/
def lemma47OriginalSplitParabolicLie (n : ℕ) (d : Fin n → ℝ) :
    LieSubalgebra ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  (lemma47SplitParabolicMatrixLie (S := ℂ) d).comap
    (symplecticComplexification (I := Fin n)).toLieHom

/-- The Levi Lie algebra on the original complexification. -/
def lemma47OriginalSplitLeviLie (n : ℕ) (d : Fin n → ℝ) :
    LieSubalgebra ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  (lemma47SplitLeviMatrixLie (S := ℂ) d).comap
    (symplecticComplexification (I := Fin n)).toLieHom

/-- The original Levi Lie algebra depends only on the signed equality
classes, including for nonminimal flags. -/
theorem lemma47OriginalSplitLeviLie_eq_of_same_blocks (n : ℕ) (d c : Fin n → ℝ)
    (h : ∀ i j : Fin n ⊕ Fin n,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) d i =
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) d j ↔
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) c i =
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) c j) :
    lemma47OriginalSplitLeviLie n d = lemma47OriginalSplitLeviLie n c := by
  ext X
  let Y := symplecticComplexification (I := Fin n) X
  change Y ∈ lemma47SplitLeviMatrixLie d ↔ Y ∈ lemma47SplitLeviMatrixLie c
  rw [mem_lemma47SplitLeviMatrixLie, mem_lemma47SplitLeviMatrixLie]
  exact ⟨fun hx i j hne ↦ hx i j (fun eq ↦ hne ((h i j).mp eq)),
    fun hx i j hne ↦ hx i j (fun eq ↦ hne ((h i j).mpr eq))⟩

theorem lemma47OriginalSplitLevi_le_parabolic (n : ℕ) (d : Fin n → ℝ) :
    lemma47OriginalSplitLeviLie n d ≤ lemma47OriginalSplitParabolicLie n d := by
  intro x hx
  exact hx.1

/-- The parabolic projection on the original complexification. -/
def lemma47OriginalSplitLeviProjection (n : ℕ) (d : Fin n → ℝ) :
    lemma47OriginalSplitParabolicLie n d →ₗ⁅ℂ⁆ lemma47OriginalSplitLeviLie n d := by
  let e := symplecticComplexification (I := Fin n)
  let i := lemma47OriginalSplitParabolicLie n d
  let L := lemma47SplitLeviMatrixLie (S := ℂ) d
  let j : i →ₗ⁅ℂ⁆ lemma47SplitParabolicMatrixLie (S := ℂ) d :=
    { toLinearMap := (e.toLieHom.comp i.incl).toLinearMap.codRestrict _ Subtype.property
      map_lie' := fun {X Y} ↦ Subtype.ext (e.map_lie X.val Y.val) }
  let p := (lemma47SplitLeviProjection (S := ℂ) d).comp j
  let q := e.symm.toLieHom.comp (L.incl.comp p)
  refine
    { toLinearMap := q.toLinearMap.codRestrict _ (fun x ↦ ?_)
      map_lie' := fun {X Y} ↦ Subtype.ext (q.map_lie X Y) }
  change e (e.symm (p x).val) ∈ L
  rw [e.apply_symm_apply]
  exact (p x).property

/-- The original projection retains the matrix entries within each
signed equality block. -/
theorem lemma47OriginalSplitLeviProjection_entry (n : ℕ) (d : Fin n → ℝ)
    (X : lemma47OriginalSplitParabolicLie n d) (i j : Fin n ⊕ Fin n) :
    (symplecticComplexification (I := Fin n) (lemma47OriginalSplitLeviProjection n d X).val).val i j =
      if OrdinaryInduction.splitDiagonalWeights (R := ℝ) d i =
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) d j
      then (symplecticComplexification (I := Fin n) X.val).val i j else 0 := by
  let e := symplecticComplexification (I := Fin n)
  let Y : lemma47SplitParabolicMatrixLie (S := ℂ) d := ⟨e X.val, X.property⟩
  change (e (e.symm (lemma47SplitLeviProjection d Y).val)).val i j = _
  rw [e.apply_symm_apply] <;> rfl

theorem lemma47OriginalSplitLeviProjection_retraction (n : ℕ) (d : Fin n → ℝ)
    (X : lemma47OriginalSplitLeviLie n d) :
    lemma47OriginalSplitLeviProjection n d
      (LieSubalgebra.inclusion (lemma47OriginalSplitLevi_le_parabolic n d) X) = X := by
  let e := symplecticComplexification (I := Fin n)
  let Y : lemma47SplitLeviMatrixLie (S := ℂ) d := ⟨e X.val, X.property⟩
  have he := congrArg Subtype.val (lemma47SplitLeviProjection_retraction d Y)
  apply Subtype.ext
  change e.symm (lemma47SplitLeviProjection d ⟨Y.val, Y.property.1⟩).val = X.val
  rw [he]
  exact e.symm_apply_apply X.val

/-- In the original Lie algebra the coarse projection recovers the
finer parabolic by inverse image, and the fine projection factors
through the intersection with the coarse Levi. -/
theorem lemma47OriginalSplitLeviProjection_stages (n : ℕ) (d c : Fin n → ℝ)
    (h : ∀ i j, OrdinaryInduction.splitDiagonalWeights (R := ℝ) c i <
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) c j →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) d i <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) d j) :
    ∃ a : lemma47OriginalSplitParabolicLie n d →ₗ⁅ℂ⁆ lemma47OriginalSplitParabolicLie n c,
      a = LieSubalgebra.inclusion
        (show lemma47OriginalSplitParabolicLie n d ≤ lemma47OriginalSplitParabolicLie n c from
          fun _ hX ↦ lemma47SplitParabolic_le_of_signed_order (S := ℂ) d c h hX) ∧
      (∀ Y : lemma47OriginalSplitParabolicLie n c,
        (lemma47OriginalSplitLeviProjection n c Y).val ∈ lemma47OriginalSplitParabolicLie n d ↔
          Y.val ∈ lemma47OriginalSplitParabolicLie n d) ∧
      ∀ X : lemma47OriginalSplitParabolicLie n d, ∃ hX,
        lemma47OriginalSplitLeviProjection n d
          ⟨(lemma47OriginalSplitLeviProjection n c (a X)).val, hX⟩ =
          lemma47OriginalSplitLeviProjection n d X := by
  let e := symplecticComplexification (I := Fin n)
  let a : lemma47OriginalSplitParabolicLie n d →ₗ⁅ℂ⁆ lemma47OriginalSplitParabolicLie n c :=
    LieSubalgebra.inclusion
      (show lemma47OriginalSplitParabolicLie n d ≤ lemma47OriginalSplitParabolicLie n c from
        fun _ hX ↦ lemma47SplitParabolic_le_of_signed_order (S := ℂ) d c h hX)
  have he (x : Fin n → ℝ) (Y : lemma47OriginalSplitParabolicLie n x) :
      e (lemma47OriginalSplitLeviProjection n x Y).val =
        (lemma47SplitLeviProjection (S := ℂ) x ⟨e Y.val, Y.property⟩).val :=
    e.apply_symm_apply _
  have hm (Y : lemma47OriginalSplitParabolicLie n c) :
      (lemma47OriginalSplitLeviProjection n c Y).val ∈ lemma47OriginalSplitParabolicLie n d ↔
        Y.val ∈ lemma47OriginalSplitParabolicLie n d := by
    change e (lemma47OriginalSplitLeviProjection n c Y).val ∈ lemma47SplitParabolicMatrixLie d ↔
      e Y.val ∈ lemma47SplitParabolicMatrixLie d
    rw [he]
    exact lemma47SplitLeviProjection_mem_fine_iff d c h ⟨e Y.val, Y.property⟩
  refine ⟨a, rfl, hm, ?_⟩
  intro X
  have hXa : (a X).val ∈ lemma47OriginalSplitParabolicLie n d := X.property
  have hZ := (hm (a X)).mpr hXa
  let Z : lemma47OriginalSplitParabolicLie n d :=
    ⟨(lemma47OriginalSplitLeviProjection n c (a X)).val, hZ⟩
  refine ⟨hZ, ?_⟩
  apply Subtype.ext
  apply e.injective
  change e (lemma47OriginalSplitLeviProjection n d Z).val =
    e (lemma47OriginalSplitLeviProjection n d X).val
  let X' : lemma47SplitParabolicMatrixLie (S := ℂ) d := ⟨e X.val, X.property⟩
  let Y' := LieSubalgebra.inclusion (lemma47SplitParabolic_le_of_signed_order d c h) X'
  let Z' : lemma47SplitParabolicMatrixLie (S := ℂ) d :=
    ⟨(lemma47SplitLeviProjection c Y').val,
      (lemma47SplitLeviProjection_mem_fine_iff d c h Y').mpr X'.property⟩
  have hZ' : (⟨e Z.val, Z.property⟩ : lemma47SplitParabolicMatrixLie (S := ℂ) d) = Z' :=
    Subtype.ext (he c (a X))
  calc
    _ = (lemma47SplitLeviProjection d ⟨e Z.val, Z.property⟩).val := he d Z
    _ = (lemma47SplitLeviProjection d Z').val :=
      congrArg (fun U : lemma47SplitParabolicMatrixLie (S := ℂ) d ↦
        (lemma47SplitLeviProjection d U).val) hZ'
    _ = (lemma47SplitLeviProjection d X').val :=
      congrArg Subtype.val (lemma47SplitLeviProjection_nested d c h X')
    _ = _ := (he d X).symm

/-- The split flag parabolic and the tangent of the actual compact group
span the original complexified symplectic Lie algebra. -/
theorem lemma47_original_parabolic_compact_tangent_span (n : ℕ) (d : Fin n → ℝ) :
    (lemma47OriginalSplitParabolicLie n d).toSubmodule ⊔
      (compactOriginalTangentInclusion n).range.toSubmodule = ⊤ := by
  let e := symplecticComplexification (I := Fin n)
  apply top_unique
  intro X _
  obtain ⟨Y, Z, hY, hZ, h⟩ := lemma47_parabolic_compact_matrix_span d (e X)
  have hZ' : -Z.val.transpose = Z.val := by rw [hZ, neg_neg]
  obtain ⟨D, hD⟩ := (compactDefiningSymplecticLieHom_mem_range_iff n Z).mpr hZ'
  have heD : e (compactOriginalTangentInclusion n D) = Z := by
    change e (e.symm (compactDefiningSymplecticLieHom n D)) = Z
    exact (e.apply_symm_apply _).trans hD
  refine Submodule.mem_sup.mpr ⟨e.symm Y, ?_, compactOriginalTangentInclusion n D,
    ⟨D, rfl⟩, ?_⟩
  · change e (e.symm Y) ∈ lemma47SplitParabolicMatrixLie (S := ℂ) d
    rw [e.apply_symm_apply]
    exact hY
  · apply e.injective
    rw [map_add]
    change e (e.symm Y) + e (compactOriginalTangentInclusion n D) = e X
    rw [e.apply_symm_apply, heD]
    exact h

end ClassicalFPP.SectionFour
