import ClassicalFPP.SectionFourLemma47ParabolicTangent
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The larger Levi and the centrality of the moving direction. -/

noncomputable section

open Matrix LieAlgebra
open scoped TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "Φ" => symplecticComplexification (I := Fin n)
local notation "D" => Fin n ⊕ Fin n

/-- The grading has weight one on the positive moving axes, weight minus
one on their symplectic partners, and weight zero on the complement. -/
def trivialLineMovingGrading (E : Finset (Fin n)) : Fin n → ℝ :=
  fun i ↦ if i ∈ E then 1 else 0

/-- The complexification of the Levi defined by the moving grading. -/
abbrev trivialLineMovingLevi (E : Finset (Fin n)) : LieSubalgebra ℂ g :=
  lemma47OriginalSplitLeviLie n (trivialLineMovingGrading E)

/-- The signed ordering of the finer flag refines the moving grading
when all moving weights are strictly larger than the fixed weights. -/
theorem trivialLineMovingGrading_signed_lt (w : Fin n → ℝ) (E : Finset (Fin n))
    (hn : ∀ i, 0 ≤ w i) (hp : ∀ i ∈ E, 0 < w i)
    (ho : ∀ i ∈ E, ∀ j ∉ E, w j < w i) (i j : D)
    (h : OrdinaryInduction.splitDiagonalWeights (R := ℝ) (trivialLineMovingGrading E) i <
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) (trivialLineMovingGrading E) j) :
    OrdinaryInduction.splitDiagonalWeights (R := ℝ) w i <
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) w j := by
  have hpos (i j : Fin n) (h : trivialLineMovingGrading E i < trivialLineMovingGrading E j) :
      w i < w j := by
    by_cases hi : i ∈ E <;> by_cases hj : j ∈ E
    · norm_num [trivialLineMovingGrading, hi, hj] at h
    · norm_num [trivialLineMovingGrading, hi, hj] at h
    · exact ho j hj i hi
    · norm_num [trivialLineMovingGrading, hi, hj] at h
  have hnonneg (i : Fin n) : 0 ≤ trivialLineMovingGrading E i := by
    unfold trivialLineMovingGrading
    split <;> norm_num
  rcases i with i | i <;> rcases j with j | j
  · exact hpos i j h
  · change trivialLineMovingGrading E i < -trivialLineMovingGrading E j at h
    linarith [hnonneg i, hnonneg j]
  · change -trivialLineMovingGrading E i < trivialLineMovingGrading E j at h
    change -w i < w j
    by_cases hi : i ∈ E
    · linarith [hp i hi, hn j]
    · by_cases hj : j ∈ E
      · linarith [hn i, hp j hj]
      · simp [trivialLineMovingGrading, hi, hj] at h
  · change -trivialLineMovingGrading E i < -trivialLineMovingGrading E j at h
    exact neg_lt_neg (hpos j i (neg_lt_neg_iff.mp h))

/-- If all moving weights precede the fixed weights in the positive
split flag, the moving parabolic contains the original parabolic. -/
theorem originalSplitParabolic_le_trivialLineMovingParabolic (w : Fin n → ℝ) (E : Finset (Fin n))
    (hn : ∀ i, 0 ≤ w i) (hp : ∀ i ∈ E, 0 < w i)
    (ho : ∀ i ∈ E, ∀ j ∉ E, w j < w i) :
    lemma47OriginalSplitParabolicLie n w ≤ lemma47OriginalSplitParabolicLie n (trivialLineMovingGrading E) := by
  intro X hX
  change ((Φ) X).val.BlockTriangular (fun i ↦
    -OrdinaryInduction.splitDiagonalWeights (R := ℝ) (trivialLineMovingGrading E) i)
  intro i j hij
  exact hX (neg_lt_neg (trivialLineMovingGrading_signed_lt w E hn hp ho i j (neg_lt_neg_iff.mp hij)))

/-- Grouping a union of positive split eigenspaces and their symplectic
partners gives a Levi containing the original split Levi. -/
theorem originalSplitLevi_le_trivialLineMovingLevi (w : Fin n → ℝ) (E : Finset (Fin n))
    (hn : ∀ i, 0 ≤ w i) (hp : ∀ i ∈ E, 0 < w i)
    (hs : ∀ i ∈ E, ∀ j, w j = w i → j ∈ E) :
    lemma47OriginalSplitLeviLie n w ≤ trivialLineMovingLevi E := by
  have hw (i j : Fin n) (h : w i = w j) :
      trivialLineMovingGrading E i = trivialLineMovingGrading E j := by
    have he : i ∈ E ↔ j ∈ E := ⟨fun hi ↦ hs i hi j h.symm, fun hj ↦ hs j hj i h⟩
    simp [trivialLineMovingGrading, he]
  have hzero (i : Fin n) (h : w i = 0) : trivialLineMovingGrading E i = 0 := by
    exact if_neg (fun hi ↦ (hp i hi).ne' h)
  intro X hX
  change (Φ) X ∈ lemma47SplitLeviMatrixLie (trivialLineMovingGrading E)
  apply (mem_lemma47SplitLeviMatrixLie _ _).mpr
  intro i j hij
  apply (mem_lemma47SplitLeviMatrixLie w _).mp hX i j
  intro h
  apply hij
  rcases i with i | i <;> rcases j with j | j
  · exact hw i j h
  · change w i = -w j at h
    change trivialLineMovingGrading E i = -trivialLineMovingGrading E j
    rw [hzero i (by linarith [hn i, hn j]), hzero j (by linarith [hn i, hn j]), neg_zero]
  · change -w i = w j at h
    change -trivialLineMovingGrading E i = trivialLineMovingGrading E j
    rw [hzero i (by linarith [hn i, hn j]), hzero j (by linarith [hn i, hn j]), neg_zero]
  · change -w i = -w j at h
    exact congrArg Neg.neg (hw i j (neg_injective h))

private def positiveMovingWeights (E : Finset (Fin n)) : D → ℝ :=
  Sum.elim (trivialLineMovingGrading E) (fun _ ↦ 0)

private def positiveMovingProjection (E : Finset (Fin n)) : Matrix D D ℂ :=
  Matrix.diagonal fun i ↦ algebraMap ℝ ℂ (positiveMovingWeights E i)

private theorem positiveMovingWeights_eq_of_splitWeights_eq (E : Finset (Fin n)) {i j : D}
    (h : OrdinaryInduction.splitDiagonalWeights (R := ℝ) (trivialLineMovingGrading E) i =
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) (trivialLineMovingGrading E) j) :
    positiveMovingWeights E i = positiveMovingWeights E j := by
  rcases i with a | a <;> rcases j with b | b
  · exact h
  · change trivialLineMovingGrading E a = -trivialLineMovingGrading E b at h
    change trivialLineMovingGrading E a = 0
    have hn (c : Fin n) : 0 ≤ trivialLineMovingGrading E c := by
      unfold trivialLineMovingGrading
      split <;> norm_num
    linarith [hn a, hn b]
  · change -trivialLineMovingGrading E a = trivialLineMovingGrading E b at h
    change 0 = trivialLineMovingGrading E b
    have hn (c : Fin n) : 0 ≤ trivialLineMovingGrading E c := by
      unfold trivialLineMovingGrading
      split <;> norm_num
    linarith [hn a, hn b]
  · rfl

private theorem positiveMovingProjection_commute (E : Finset (Fin n))
    (X : trivialLineMovingLevi E) : Commute ((Φ) X.val).val (positiveMovingProjection E) := by
  apply (commute_realDiagonal_iff_support _ _).mpr
  intro i j hij
  exact (mem_lemma47SplitLeviMatrixLie _ _).mp X.property i j
    (fun he ↦ hij (positiveMovingWeights_eq_of_splitWeights_eq E he))

private theorem positiveMovingProjection_trace (E : Finset (Fin n)) (X : g) :
    Matrix.trace (positiveMovingProjection E * ((Φ) X).val) =
      ∑ i ∈ E, ((Φ) X).val (.inl i) (.inl i) := by
  simp only [positiveMovingProjection, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul,
    Fintype.sum_sum_type, positiveMovingWeights, Sum.elim_inl, Sum.elim_inr, map_zero,
    zero_mul, Finset.sum_const_zero, add_zero, trivialLineMovingGrading, apply_ite, map_one,
    ite_mul, one_mul, ← Finset.sum_filter]
  rw [show Finset.univ.filter (fun i ↦ i ∈ E) = E by ext i; simp]

/-- The moving diagonal functional is the trace on the positive moving
space. Its restriction to the derived algebra of the larger Levi is zero. -/
theorem trivialLineMovingEvaluation_zero_on_derived (E : Finset (Fin n))
    (X : trivialLineMovingLevi E)
    (hX : X ∈ LieAlgebra.derivedSeries ℂ (trivialLineMovingLevi E) 1) :
    (∑ i ∈ E, ((Φ) X.val).val (.inl i) (.inl i)) = 0 := by
  let L := trivialLineMovingLevi E
  let f : L →ₗ[ℂ] ℂ :=
    (Matrix.traceLinearMap D ℂ ℂ).comp
      ((LinearMap.mulLeft ℂ (positiveMovingProjection E)).comp
        (((LieAlgebra.Symplectic.sp (Fin n) ℂ).incl.toLinearMap).comp
          ((Φ).toLinearMap.comp L.incl.toLinearMap)))
  have hbr (U V : L) : f ⁅U, V⁆ = 0 := by
    let M := positiveMovingProjection E
    let A := ((Φ) U.val).val
    let B := ((Φ) V.val).val
    have hM : A * M = M * A := positiveMovingProjection_commute E U
    change Matrix.trace (M * ((Φ) ⁅U.val, V.val⁆).val) = 0
    rw [(Φ).map_lie]
    change Matrix.trace (M * (A * B - B * A)) = 0
    rw [Matrix.mul_sub, Matrix.trace_sub, sub_eq_zero, ← Matrix.mul_assoc, ← hM,
      Matrix.mul_assoc, Matrix.trace_mul_comm A, Matrix.mul_assoc]
  rw [← positiveMovingProjection_trace]
  change f X = 0
  have hs : X ∈ Submodule.span ℂ {x : L | ∃ a b : L, ⁅a, b⁆ = x} := by
    rw [← LieAlgebra.coe_derivedSeries_one_eq]
    exact hX
  clear hX
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, rfl⟩ := hx
    exact hbr a b
  | zero => exact map_zero f
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [map_smul, hx, smul_zero]

end ClassicalFPP.SectionFour
