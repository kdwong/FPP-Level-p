import ClassicalFPP.SectionFourPlaneDiscreteSeriesOrthogonalSum
import Mathlib.Analysis.Complex.Trigonometric

/-! Compact irreducibility of the positive-degree extreme constituents. -/

noncomputable section

open Matrix Representation
open scoped Matrix TensorProduct Matrix.Norms.Operator Manifold ContDiff

set_option autoImplicit false

namespace ClassicalFPP.SectionFour.RealPlane

/-- The selected rotation has eigenvalue `i` on the positive degree-`j`
weight line. -/
private theorem planeDiscrete_positive_character_quarter_turn
    (j : ℕ) (hj : 0 < j) :
    (((Real.cos (Real.pi / (2 * j)) : ℂ) +
      Complex.I * (Real.sin (Real.pi / (2 * j)) : ℂ)) ^ j) = Complex.I := by
  let t : ℝ := Real.pi / (2 * j)
  have harg : (j : ℂ) * (t : ℂ) = (Real.pi / 2 : ℂ) := by
    have hjc : (j : ℂ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
    dsimp [t]
    push_cast
    field_simp
  change ((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)) ^ j = Complex.I
  calc
    ((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)) ^ j =
        (Complex.cos (t : ℂ) + Complex.sin (t : ℂ) * Complex.I) ^ j := by
          rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
          ring
    _ = Complex.cos ((j : ℂ) * (t : ℂ)) +
          Complex.sin ((j : ℂ) * (t : ℂ)) * Complex.I :=
      Complex.cos_add_sin_mul_I_pow j (t : ℂ)
    _ = Complex.I := by
      rw [harg]
      simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]

/-- The selected rotation has eigenvalue `-i` on the negative degree-`j`
weight line. -/
private theorem planeDiscrete_negative_character_quarter_turn
    (j : ℕ) (hj : 0 < j) :
    (((Real.cos (Real.pi / (2 * j)) : ℂ) -
      Complex.I * (Real.sin (Real.pi / (2 * j)) : ℂ)) ^ j) = -Complex.I := by
  have h := congrArg star (planeDiscrete_positive_character_quarter_turn j hj)
  simp only [Complex.star_def, map_pow, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I] at h
  simpa only [neg_mul, sub_eq_add_neg] using h

private theorem planeDiscreteExtremeBasis_zero (j : ℕ) (hj : 0 < j) :
    planeDiscreteExtremeBasis j hj 0 =
      ⟨planeDiscretePositiveTensor j,
        planeDiscretePositiveTensor_mem_extremeSpan j⟩ := by
  apply Subtype.ext
  exact Module.Basis.coe_span_apply (planeDiscreteExtremeTensor_linearIndependent j hj) 0

private theorem planeDiscreteExtremeBasis_one (j : ℕ) (hj : 0 < j) :
    planeDiscreteExtremeBasis j hj 1 =
      ⟨planeDiscreteNegativeTensor j,
        planeDiscreteNegativeTensor_mem_extremeSpan j⟩ := by
  apply Subtype.ext
  exact Module.Basis.coe_span_apply (planeDiscreteExtremeTensor_linearIndependent j hj) 1

/-- A quarter turn in degree `j` acts by `i` and `-i` on the two
distinguished weight vectors. -/
theorem planeDiscreteExtremeCompactType_quarter_turn (j : ℕ) (hj : 0 < j) :
    planeDiscreteExtremeCompactType j
        (planeDiscreteCircleRotation (Real.pi / (2 * j)))
        (planeDiscreteExtremeBasis j hj 0) =
          Complex.I • planeDiscreteExtremeBasis j hj 0 ∧
    planeDiscreteExtremeCompactType j
        (planeDiscreteCircleRotation (Real.pi / (2 * j)))
        (planeDiscreteExtremeBasis j hj 1) =
          (-Complex.I) • planeDiscreteExtremeBasis j hj 1 := by
  constructor
  · rw [planeDiscreteExtremeBasis_zero,
      planeDiscreteExtremeCompactType_positive_circle,
      planeDiscrete_positive_character_quarter_turn j hj]
  · rw [planeDiscreteExtremeBasis_one,
      planeDiscreteExtremeCompactType_negative_circle,
      planeDiscrete_negative_character_quarter_turn j hj]

/-- The quarter-turn acts diagonally in the extreme-tensor basis. -/
theorem planeDiscreteExtremeCompactType_quarter_turn_coordinates
    (j : ℕ) (hj : 0 < j) (v : planeDiscreteExtremeSpan j) :
    let b := planeDiscreteExtremeBasis j hj
    let T := planeDiscreteExtremeCompactType j
      (planeDiscreteCircleRotation (Real.pi / (2 * j)))
    b.repr (T v) 0 = Complex.I * b.repr v 0 ∧
      b.repr (T v) 1 = -Complex.I * b.repr v 1 := by
  let b := planeDiscreteExtremeBasis j hj
  let T := planeDiscreteExtremeCompactType j
    (planeDiscreteCircleRotation (Real.pi / (2 * j)))
  have hdec : v = b.repr v 0 • b 0 + b.repr v 1 • b 1 := by
    simpa only [Fin.sum_univ_two] using (b.sum_repr v).symm
  have hT := planeDiscreteExtremeCompactType_quarter_turn j hj
  have hT0 : T (b 0) = Complex.I • b 0 := hT.1
  have hT1 : T (b 1) = (-Complex.I) • b 1 := hT.2
  have hTv : T v =
      (Complex.I * b.repr v 0) • b 0 +
      (-Complex.I * b.repr v 1) • b 1 := by
    calc
      T v = T (b.repr v 0 • b 0 + b.repr v 1 • b 1) := congrArg T hdec
      _ = _ := by
        rw [map_add, map_smul, map_smul, hT0, hT1,
          smul_smul, smul_smul]
        congr 1 <;> ring
  change b.repr (T v) 0 = Complex.I * b.repr v 0 ∧
    b.repr (T v) 1 = -Complex.I * b.repr v 1
  constructor
  · rw [hTv]
    simp
  · rw [hTv]
    simp

/-- The two eigenspace projections are polynomials in the selected
rotation. -/
theorem planeDiscreteExtremeCompactType_quarter_turn_projections
    (j : ℕ) (hj : 0 < j) (v : planeDiscreteExtremeSpan j) :
    let b := planeDiscreteExtremeBasis j hj
    let T := planeDiscreteExtremeCompactType j
      (planeDiscreteCircleRotation (Real.pi / (2 * j)))
    T v + Complex.I • v =
      ((2 : ℂ) * Complex.I * b.repr v 0) • b 0 ∧
    T v + (-Complex.I) • v =
      (-((2 : ℂ) * Complex.I * b.repr v 1)) • b 1 := by
  let b := planeDiscreteExtremeBasis j hj
  let T := planeDiscreteExtremeCompactType j
    (planeDiscreteCircleRotation (Real.pi / (2 * j)))
  have hc : b.repr (T v) 0 = Complex.I * b.repr v 0 ∧
      b.repr (T v) 1 = -Complex.I * b.repr v 1 :=
    planeDiscreteExtremeCompactType_quarter_turn_coordinates j hj v
  change T v + Complex.I • v =
      ((2 : ℂ) * Complex.I * b.repr v 0) • b 0 ∧
    T v + (-Complex.I) • v =
      (-((2 : ℂ) * Complex.I * b.repr v 1)) • b 1
  constructor
  · apply b.repr.injective
    ext i
    fin_cases i
    · simp [map_add, map_smul]
      rw [hc.1]
      ring
    · simp [map_add, map_smul]
      rw [hc.2]
      ring
  · apply b.repr.injective
    ext i
    fin_cases i
    · simp [map_add, map_smul]
      rw [hc.1]
      ring
    · simp [map_add, map_smul]
      rw [hc.2]
      ring

/-- For positive degree, the two extreme weight lines and their exchange by
reflection form an irreducible representation of the actual orthogonal
plane. -/
theorem planeDiscreteExtremeCompactType_irreducible (j : ℕ) (hj : 0 < j) :
    (⊥ : Subrepresentation (planeDiscreteExtremeCompactType j)) ≠ ⊤ ∧
      ∀ S : Subrepresentation (planeDiscreteExtremeCompactType j),
        S = ⊥ ∨ S = ⊤ := by
  let ρ := planeDiscreteExtremeCompactType j
  let b := planeDiscreteExtremeBasis j hj
  let r := planeDiscreteCircleRotation (Real.pi / (2 * j))
  have hq := planeDiscreteExtremeCompactType_quarter_turn_projections j hj
  have href0 : ρ planeOriginalPlaneReflection (b 0) = b 1 := by
    rw [planeDiscreteExtremeBasis_zero, planeDiscreteExtremeBasis_one]
    exact planeDiscreteExtremeCompactType_reflection_positive j
  have href1 : ρ planeOriginalPlaneReflection (b 1) = b 0 := by
    rw [planeDiscreteExtremeBasis_one, planeDiscreteExtremeBasis_zero]
    exact planeDiscreteExtremeCompactType_reflection_negative j
  have hbt : (⊥ : Subrepresentation ρ) ≠ ⊤ := by
    intro he
    have hb : b 0 ∈ (⊤ : Subrepresentation ρ) := Submodule.mem_top
    rw [← he] at hb
    exact (b.linearIndependent.ne_zero 0) ((Submodule.mem_bot ℂ).mp hb)
  refine ⟨hbt, ?_⟩
  intro S
  by_cases hS : S = ⊥
  · exact Or.inl hS
  right
  have hSm : S.toSubmodule ≠ ⊥ :=
    fun he => hS (Subrepresentation.toSubmodule_injective he)
  obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hSm
  have hcoords : b.repr v 0 ≠ 0 ∨ b.repr v 1 ≠ 0 := by
    by_contra h
    push_neg at h
    have hdec : v = b.repr v 0 • b 0 + b.repr v 1 • b 1 := by
      simpa only [Fin.sum_univ_two] using (b.sum_repr v).symm
    exact hv0 (by simpa [h.1, h.2] using hdec)
  have hb0 : b 0 ∈ S.toSubmodule := by
    rcases hcoords with h0 | h1
    · let c : ℂ := (2 : ℂ) * Complex.I * b.repr v 0
      have hc : c ≠ 0 := by
        dsimp [c]
        exact mul_ne_zero (by norm_num) h0
      have hp : ρ r v + Complex.I • v = c • b 0 := (hq v).1
      have hmem : c • b 0 ∈ S.toSubmodule := by
        rw [← hp]
        exact S.toSubmodule.add_mem
          (S.apply_mem_toSubmodule r hvS) (S.toSubmodule.smul_mem _ hvS)
      have hs := S.toSubmodule.smul_mem c⁻¹ hmem
      simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using hs
    · let c : ℂ := -((2 : ℂ) * Complex.I * b.repr v 1)
      have hc : c ≠ 0 := by
        dsimp [c]
        exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) h1)
      have hp : ρ r v + (-Complex.I) • v = c • b 1 := (hq v).2
      have hmem : c • b 1 ∈ S.toSubmodule := by
        rw [← hp]
        exact S.toSubmodule.add_mem
          (S.apply_mem_toSubmodule r hvS) (S.toSubmodule.smul_mem _ hvS)
      have hs := S.toSubmodule.smul_mem c⁻¹ hmem
      have hb1 : b 1 ∈ S.toSubmodule := by
        simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using hs
      have hr := S.apply_mem_toSubmodule planeOriginalPlaneReflection hb1
      rwa [href1] at hr
  have hb1 : b 1 ∈ S.toSubmodule := by
    have hr := S.apply_mem_toSubmodule planeOriginalPlaneReflection hb0
    rwa [href0] at hr
  apply Subrepresentation.toSubmodule_injective
  apply (Submodule.eq_top_iff').2
  intro w
  rw [← b.sum_repr w]
  apply Submodule.sum_mem
  intro i _
  fin_cases i
  · exact S.toSubmodule.smul_mem _ hb0
  · exact S.toSubmodule.smul_mem _ hb1

end ClassicalFPP.SectionFour.RealPlane
