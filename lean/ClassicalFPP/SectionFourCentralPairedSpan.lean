import ClassicalFPP.SectionFourCentralCartanDecomposition
import ClassicalFPP.SectionFourCentralCircle

/-! Paired compact coordinates of the central common Cartan. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped BigOperators Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

private def pairedFirstIndices : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ i.val < s)

private theorem mul_cast_indicator (z : ℂ) (p : Prop) [Decidable p] :
    z * (↑(if p then (1 : ℝ) else 0) : ℂ) = if p then z else 0 := by
  by_cases hp : p <;> simp [hp]

/-- An anti-invariant diagonal function is a linear combination of the
mirrored differences, with the first-member values as coefficients. -/
theorem centralAntiFunction_paired_expansion (v : Fin n → ℂ)
    (hv : ∀ k, v (centralPairedAxes s hs k) = -v k) :
    v = ∑ i ∈ pairedFirstIndices s,
      v i • (fun k : Fin n ↦ (centralCircleCoordinates i k : ℂ)) := by
  funext k
  have hsum (a : Fin n) :
      (∑ i ∈ pairedFirstIndices s, if i = a then v i else 0) =
        if a.val < s then v a else 0 := by
    simp [pairedFirstIndices]
  have hrevEq (i : Fin n) : k = i.rev ↔ i = k.rev := by
    constructor
    · intro h
      have he := congrArg Fin.rev h
      simpa only [Fin.rev_rev] using he.symm
    · intro h
      have he := congrArg Fin.rev h
      simpa only [Fin.rev_rev] using he.symm
  have hcoord :
      (∑ i ∈ pairedFirstIndices s,
        v i • (fun k : Fin n ↦ (centralCircleCoordinates i k : ℂ))) k =
          (if k.val < s then v k else 0) -
            (if k.rev.val < s then v k.rev else 0) := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      centralCircleCoordinates, Pi.sub_apply, Pi.single_apply,
      Complex.ofReal_sub, mul_sub]
    calc
      (∑ i ∈ pairedFirstIndices s,
        (v i * ↑(if k = i then (1 : ℝ) else 0) -
          v i * ↑(if k = i.rev then (1 : ℝ) else 0))) =
          ∑ i ∈ pairedFirstIndices s,
            ((if i = k then v i else 0) - (if i = k.rev then v i else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        have hki : k = i ↔ i = k := eq_comm
        simp only [hki, hrevEq i]
        rw [mul_cast_indicator, mul_cast_indicator]
      _ = _ := by rw [Finset.sum_sub_distrib, hsum k, hsum k.rev]
  rw [hcoord]
  by_cases hl : k.val < s
  · have hr : ¬ k.rev.val < s := by simp only [Fin.val_rev]; omega
    simp only [if_pos hl, if_neg hr, sub_zero]
  · by_cases hr : n - s ≤ k.val
    · have hrev : k.rev.val < s := by simp only [Fin.val_rev]; omega
      have hσ : centralPairedAxes s hs k = k.rev := by
        rw [centralPairedAxes_apply, if_pos (Or.inr hr)]
      have hh := hv k
      rw [hσ] at hh
      have hh' : v k = -v k.rev := by rw [hh]; simp
      simpa only [if_neg hl, if_pos hrev, zero_sub] using hh'
    · have hσ : centralPairedAxes s hs k = k := by
        rw [centralPairedAxes_apply, if_neg (not_or.mpr ⟨hl, hr⟩)]
      have hz : v k = 0 := by
        have h := hv k
        rw [hσ] at h
        linear_combination (1 / 2 : ℂ) * h
      have hrev : ¬ k.rev.val < s := by simp only [Fin.val_rev]; omega
      simp only [if_neg hl, if_neg hrev, sub_zero, hz]

/-- Diagonal coordinates of the compact part of the common Cartan. -/
theorem centralAntiLift_commonCoordinates (v : Fin n → ℂ) :
    (centralCommonCoordinates s hs (centralAntiLift s hs v)).val =
      Matrix.diagonal (nativeSignedDiagonal (centralAntiComponent s hs v)) := by
  let R : Fin n → ℝ := fun i ↦ (centralAntiComponent s hs v i).re
  let J : Fin n → ℝ := fun i ↦ (centralAntiComponent s hs v i).im
  have hR : ∀ i, R (centralPairedAxes s hs i) = -R i := by
    intro i
    exact congrArg Complex.re (centralAntiComponent_paired s hs v i)
  have hJ : ∀ i, J (centralPairedAxes s hs i) = -J i := by
    intro i
    exact congrArg Complex.im (centralAntiComponent_paired s hs v i)
  change (centralCommonCoordinates s hs
      (originalNativeParameterElement n R +
        Complex.I • originalNativeParameterElement n J)).val = _
  rw [map_add, map_smul]
  change (centralCommonCoordinates s hs (originalNativeParameterElement n R)).val +
    Complex.I • (centralCommonCoordinates s hs (originalNativeParameterElement n J)).val = _
  rw [centralCommonCoordinates_parameter s hs R hR,
    centralCommonCoordinates_parameter s hs J hJ]
  simp only [Matrix.diagonal_neg, Matrix.fromBlocks_diagonal]
  rw [← Matrix.diagonal_smul, Matrix.diagonal_add]
  congr 1
  funext k
  rcases k with i | i
  · change ((centralAntiComponent s hs v i).re : ℂ) +
      Complex.I * ((centralAntiComponent s hs v i).im : ℂ) =
        centralAntiComponent s hs v i
    simpa only [mul_comm] using (Complex.re_add_im (centralAntiComponent s hs v i))
  · change -((centralAntiComponent s hs v i).re : ℂ) +
      Complex.I * -((centralAntiComponent s hs v i).im : ℂ) =
        -centralAntiComponent s hs v i
    have he := congrArg Neg.neg (Complex.re_add_im (centralAntiComponent s hs v i))
    simpa only [neg_add_rev, neg_mul, mul_neg, add_comm, mul_comm] using he

/-- The compact summand is the linear combination of the actual paired
Cartan directions prescribed by its diagonal coordinates. -/
theorem centralAntiLift_paired_expansion (v : Fin n → ℂ) :
    centralAntiLift s hs v =
      ∑ i ∈ pairedFirstIndices s,
        centralAntiComponent s hs v i •
          ((centralPairedCartanDirection i).val :
            ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := by
  let a := centralAntiComponent s hs v
  have ha : ∀ i, a (centralPairedAxes s hs i) = -a i :=
    centralAntiComponent_paired s hs v
  have hf := centralAntiFunction_paired_expansion s hs a ha
  apply (centralCommonCoordinates s hs).injective
  apply Subtype.ext
  change (centralCommonCoordinates s hs (centralAntiLift s hs v)).val =
    (centralCommonCoordinates s hs
      (∑ i ∈ pairedFirstIndices s,
        centralAntiComponent s hs v i •
          ((centralPairedCartanDirection i).val :
            ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ))).val
  rw [centralAntiLift_commonCoordinates]
  rw [map_sum]
  simp only [map_smul]
  have hm (i : Fin n) (hi : i ∈ pairedFirstIndices s) :
      ((LieAlgebra.Symplectic.sp (Fin n) ℂ).toSubmodule.subtype
        (centralCommonCoordinates s hs (centralPairedCartanDirection i).val)) =
          Matrix.diagonal (nativeSignedDiagonal
            (fun k ↦ (centralCircleCoordinates i k : ℂ))) := by
    change (centralCommonCoordinates s hs (centralPairedCartanDirection i).val).val = _
    rw [centralPairedDirection_commonCoordinates s hs i (Finset.mem_filter.mp hi).2]
    simp only [Matrix.diagonal_neg, Matrix.fromBlocks_diagonal]
    rfl
  change Matrix.diagonal (nativeSignedDiagonal a) =
    (∑ i ∈ pairedFirstIndices s,
      centralAntiComponent s hs v i •
        centralCommonCoordinates s hs (centralPairedCartanDirection i).val).val
  change Matrix.diagonal (nativeSignedDiagonal a) =
    ((LieAlgebra.Symplectic.sp (Fin n) ℂ).toSubmodule.subtype)
      (∑ i ∈ pairedFirstIndices s,
        centralAntiComponent s hs v i •
          centralCommonCoordinates s hs (centralPairedCartanDirection i).val)
  rw [map_sum]
  simp only [map_smul]
  ext k l
  by_cases hkl : k = l
  · subst l
    rcases k with k | k
    · simp only [Matrix.diagonal_apply_eq, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, nativeSignedDiagonal, Sum.elim_inl]
      rw [congrFun hf k]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hm i hi]
      simp [nativeSignedDiagonal, a]
    · simp only [Matrix.diagonal_apply_eq, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, nativeSignedDiagonal, Sum.elim_inr]
      rw [congrFun hf k]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hm i hi]
      simp [nativeSignedDiagonal, a]
  · simp only [Matrix.diagonal_apply, hkl, ite_false,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    rw [hm i hi]
    simp [Matrix.diagonal_apply, hkl]

/-- A paired compact direction in the actual common Cartan. -/
def centralPairedCommonCartan (i : Fin n) (hi : i.val < s) :
    centralCommonCartan s hs := by
  refine ⟨(centralPairedCartanDirection i).val, ?_⟩
  rw [centralPairedCartanDirection_parameter]
  exact centralParameter_mem_commonCartan s hs (centralCircleCoordinates i)
    (centralCircleCoordinates_paired s hs i hi)

/-- A linear functional vanishing on the split eigenspace is evaluated
by the paired compact directions and the anti-invariant diagonal coordinates. -/
theorem centralCommonCartan_eval_of_split_zero
    (f : Module.Dual ℂ (centralCommonCartan s hs))
    (hsplit : ∀ H : centralCommonCartan s hs,
      complexificationLieEquiv (symplecticNegativeTranspose (ι := Fin n)) H.val =
        -H.val → f H = 0)
    (H : centralCommonCartan s hs) :
    f H = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < s),
      if hi : i.val < s then
        centralAntiComponent s hs ((centralCommonCoordinates s hs H.val).val.toBlocks₁₁.diag) i *
          f (centralPairedCommonCartan s hs i hi)
      else 0 := by
  let v : Fin n → ℂ :=
    ((centralCommonCoordinates s hs H.val).val.toBlocks₁₁.diag)
  let A : centralCommonCartan s hs :=
    ⟨centralInvariantLift s hs v,
      centralComplexSplitSpan_le_commonCartan s hs
        (centralInvariantLift_mem_splitSpan s hs v)⟩
  let B : centralCommonCartan s hs :=
    ⟨centralAntiLift s hs v, centralAntiLift_mem_commonCartan s hs v⟩
  have hA : f A = 0 := by
    apply hsplit
    exact centralComplexSplitSpan_theta_neg s hs
      ⟨A.val, centralInvariantLift_mem_splitSpan s hs v⟩
  let pair (i : Fin n) : centralCommonCartan s hs :=
    if hi : i.val < s then centralPairedCommonCartan s hs i hi else 0
  have hB : B = ∑ i ∈ pairedFirstIndices s,
      centralAntiComponent s hs v i • pair i := by
    apply Subtype.ext
    change centralAntiLift s hs v =
      ((∑ i ∈ pairedFirstIndices s,
        centralAntiComponent s hs v i • pair i :
          centralCommonCartan s hs) :
            ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ)
    rw [centralAntiLift_paired_expansion s hs v]
    change _ = (centralCommonCartan s hs).incl.toLinearMap
      (∑ i ∈ pairedFirstIndices s, centralAntiComponent s hs v i • pair i)
    rw [map_sum]
    simp only [map_smul]
    apply Finset.sum_congr rfl
    intro i hi
    have his : i.val < s := (Finset.mem_filter.mp hi).2
    simp [pair, his, centralPairedCommonCartan]
  have hdecomp : H = A + B := by
    apply Subtype.ext
    exact centralCommonCartan_decomposition s hs H
  calc
    f H = f B := by rw [hdecomp, map_add, hA, zero_add]
    _ = _ := by
      rw [hB, map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have his : i.val < s := (Finset.mem_filter.mp hi).2
      simp only [pair, dif_pos his, map_smul, smul_eq_mul, v]

/-- A linear functional on the common Cartan is determined by its values
on the split eigenspace and the paired compact directions. -/
theorem centralCommonCartan_linear_zero_of_split_paired
    (f : Module.Dual ℂ (centralCommonCartan s hs))
    (hsplit : ∀ H : centralCommonCartan s hs,
      complexificationLieEquiv (symplecticNegativeTranspose (ι := Fin n)) H.val =
        -H.val → f H = 0)
    (hpair : ∀ (i : Fin n) (hi : i.val < s),
      f (centralPairedCommonCartan s hs i hi) = 0)
    (H : centralCommonCartan s hs) : f H = 0 := by
  rw [centralCommonCartan_eval_of_split_zero s hs f hsplit H]
  apply Finset.sum_eq_zero
  intro i hi
  have his : i.val < s := (Finset.mem_filter.mp hi).2
  rw [dif_pos his, hpair i his, mul_zero]

end ClassicalFPP.SectionFour
