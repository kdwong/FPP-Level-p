import ClassicalFPP.SectionFourPlaneDiscreteSeriesCompactIrreducible

/-! Separation of orthogonal-plane constituents by their circle characters. -/

noncomputable section

open Matrix Representation
open scoped Matrix TensorProduct Matrix.Norms.Operator Manifold ContDiff

set_option autoImplicit false

namespace ClassicalFPP.SectionFour.RealPlane

/-- At the quarter-turn for degree `l`, both characters of every smaller
positive degree `j` have positive real part. -/
theorem planeDiscrete_smaller_character_quarter_turn_real_pos
    (j l : ℕ) (hj : 0 < j) (hjl : j < l) :
    0 < (((Real.cos (Real.pi / (2 * l)) : ℂ) +
      Complex.I * (Real.sin (Real.pi / (2 * l)) : ℂ)) ^ j).re ∧
    0 < (((Real.cos (Real.pi / (2 * l)) : ℂ) -
      Complex.I * (Real.sin (Real.pi / (2 * l)) : ℂ)) ^ j).re := by
  let t : ℝ := Real.pi / (2 * l)
  have hlpos : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have hlt : (j : ℝ) < l := by exact_mod_cast hjl
  have htpos : 0 < t := div_pos Real.pi_pos (by positivity)
  have hprod : (j : ℝ) * t < Real.pi / 2 := by
    calc
      (j : ℝ) * t < (l : ℝ) * t := mul_lt_mul_of_pos_right hlt htpos
      _ = Real.pi / 2 := by
        dsimp [t]
        field_simp
  have hjnonneg : (0 : ℝ) ≤ j := by exact_mod_cast (Nat.zero_le j)
  have hprodnonneg : 0 ≤ (j : ℝ) * t := mul_nonneg hjnonneg htpos.le
  have hcos : 0 < Real.cos ((j : ℝ) * t) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hprod⟩
  have hpow :
      ((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)) ^ j =
        (Real.cos ((j : ℝ) * t) : ℂ) +
          Complex.I * (Real.sin ((j : ℝ) * t) : ℂ) := by
    calc
      _ = (Complex.cos (t : ℂ) + Complex.sin (t : ℂ) * Complex.I) ^ j := by
        rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
        ring
      _ = Complex.cos ((j : ℂ) * (t : ℂ)) +
          Complex.sin ((j : ℂ) * (t : ℂ)) * Complex.I :=
        Complex.cos_add_sin_mul_I_pow j (t : ℂ)
      _ = _ := by
        push_cast
        ring
  have hstar :
      star ((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)) =
        ((Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ)) := by
    simp only [Complex.star_def, map_add, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
    ring
  change 0 < (((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)) ^ j).re ∧
    0 < (((Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ)) ^ j).re
  constructor
  · rw [hpow]
    simpa only [Complex.add_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, sub_zero, add_zero] using hcos
  · rw [← hstar, ← star_pow, hpow]
    simpa only [Complex.star_def, Complex.conj_re, Complex.add_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero] using hcos

/-- The selected quarter-turn in positive degree has no eigenvector whose
eigenvalue has positive real part. -/
theorem planeDiscrete_quarter_turn_no_positive_real_eigenvector
    (l : ℕ) (hl : 0 < l) (α : ℂ) (hα : 0 < α.re)
    (v : planeDiscreteExtremeSpan l)
    (hv : planeDiscreteExtremeCompactType l
      (planeDiscreteCircleRotation (Real.pi / (2 * l))) v = α • v) :
    v = 0 := by
  let b := planeDiscreteExtremeBasis l hl
  have hcoord := planeDiscreteExtremeCompactType_quarter_turn_coordinates l hl v
  have hαI : α ≠ Complex.I := by
    intro he
    rw [he] at hα
    norm_num at hα
  have hαnegI : α ≠ -Complex.I := by
    intro he
    rw [he] at hα
    norm_num at hα
  have h0 : b.repr v 0 = 0 := by
    have heq : Complex.I * b.repr v 0 = α * b.repr v 0 := by
      calc
        _ = b.repr (planeDiscreteExtremeCompactType l
              (planeDiscreteCircleRotation (Real.pi / (2 * l))) v) 0 := hcoord.1.symm
        _ = α * b.repr v 0 := by rw [hv, map_smul]; rfl
    have hm : (Complex.I - α) * b.repr v 0 = 0 := by
      rw [sub_mul, sub_eq_zero.mpr heq]
    exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr (Ne.symm hαI))
  have h1 : b.repr v 1 = 0 := by
    have heq : -Complex.I * b.repr v 1 = α * b.repr v 1 := by
      calc
        _ = b.repr (planeDiscreteExtremeCompactType l
              (planeDiscreteCircleRotation (Real.pi / (2 * l))) v) 1 := hcoord.2.symm
        _ = α * b.repr v 1 := by rw [hv, map_smul]; rfl
    have hm : (-Complex.I - α) * b.repr v 1 = 0 := by
      rw [sub_mul, sub_eq_zero.mpr heq]
    exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr (Ne.symm hαnegI))
  apply b.repr.injective
  rw [map_zero]
  ext i
  fin_cases i <;> assumption

/-- Distinct positive degrees have no nonzero intertwiner from the smaller
extreme orthogonal-plane constituent to the larger one. -/
theorem planeDiscreteExtremeCompactType_no_intertwiner_of_lt
    (j l : ℕ) (hj : 0 < j) (hjl : j < l)
    (f : (planeDiscreteExtremeCompactType j).IntertwiningMap
      (planeDiscreteExtremeCompactType l)) :
    f = 0 := by
  have hl : 0 < l := by omega
  let t : ℝ := Real.pi / (2 * l)
  let r := planeDiscreteCircleRotation t
  let vp : planeDiscreteExtremeSpan j :=
    ⟨planeDiscretePositiveTensor j, planeDiscretePositiveTensor_mem_extremeSpan j⟩
  let vn : planeDiscreteExtremeSpan j :=
    ⟨planeDiscreteNegativeTensor j, planeDiscreteNegativeTensor_mem_extremeSpan j⟩
  let αp : ℂ := ((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)) ^ j
  let αn : ℂ := ((Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ)) ^ j
  have hα := planeDiscrete_smaller_character_quarter_turn_real_pos j l hj hjl
  have hp : f vp = 0 := by
    apply planeDiscrete_quarter_turn_no_positive_real_eigenvector l hl αp hα.1
    change (planeDiscreteExtremeCompactType l) r (f vp) = αp • f vp
    calc
      _ = f ((planeDiscreteExtremeCompactType j) r vp) :=
        (IntertwiningMap.isIntertwining
          (ρ := planeDiscreteExtremeCompactType j)
          (σ := planeDiscreteExtremeCompactType l) f r vp).symm
      _ = αp • f vp := by
        rw [planeDiscreteExtremeCompactType_positive_circle, map_smul]
  have hn : f vn = 0 := by
    apply planeDiscrete_quarter_turn_no_positive_real_eigenvector l hl αn hα.2
    change (planeDiscreteExtremeCompactType l) r (f vn) = αn • f vn
    calc
      _ = f ((planeDiscreteExtremeCompactType j) r vn) :=
        (IntertwiningMap.isIntertwining
          (ρ := planeDiscreteExtremeCompactType j)
          (σ := planeDiscreteExtremeCompactType l) f r vn).symm
      _ = αn • f vn := by
        rw [planeDiscreteExtremeCompactType_negative_circle, map_smul]
  let b := planeDiscreteExtremeBasis j hj
  have hb0eq : b 0 = vp := by
    apply Subtype.ext
    exact Module.Basis.coe_span_apply
      (planeDiscreteExtremeTensor_linearIndependent j hj) 0
  have hb1eq : b 1 = vn := by
    apply Subtype.ext
    exact Module.Basis.coe_span_apply
      (planeDiscreteExtremeTensor_linearIndependent j hj) 1
  have hb0 : f (b 0) = 0 := by
    rw [hb0eq]
    exact hp
  have hb1 : f (b 1) = 0 := by
    rw [hb1eq]
    exact hn
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  have hdec : v = b.repr v 0 • b 0 + b.repr v 1 • b 1 := by
    simpa only [Fin.sum_univ_two] using (b.sum_repr v).symm
  rw [hdec]
  simp [hb0, hb1]

/-- Extreme orthogonal-plane constituents of distinct positive degrees are
inequivalent. -/
theorem planeDiscreteExtremeCompactType_inequivalent
    (j l : ℕ) (hj : 0 < j) (hl : 0 < l) (hjl : j ≠ l) :
    ¬ Nonempty ((planeDiscreteExtremeCompactType j).Equiv
      (planeDiscreteExtremeCompactType l)) := by
  rintro ⟨e⟩
  rcases lt_or_gt_of_ne hjl with hlt | hgt
  · have hz := planeDiscreteExtremeCompactType_no_intertwiner_of_lt j l hj hlt
      e.toIntertwiningMap
    have hb : e.toLinearEquiv (planeDiscreteExtremeBasis j hj 0) = 0 := by
      have h := congrArg
        (fun f : (planeDiscreteExtremeCompactType j).IntertwiningMap
          (planeDiscreteExtremeCompactType l) =>
          f (planeDiscreteExtremeBasis j hj 0)) hz
      simpa using h
    exact (planeDiscreteExtremeBasis j hj).linearIndependent.ne_zero 0
      (e.toLinearEquiv.injective (by simpa using hb))
  · have hz := planeDiscreteExtremeCompactType_no_intertwiner_of_lt l j hl hgt
      e.symm.toIntertwiningMap
    have hb : e.symm.toLinearEquiv (planeDiscreteExtremeBasis l hl 0) = 0 := by
      have h := congrArg
        (fun f : (planeDiscreteExtremeCompactType l).IntertwiningMap
          (planeDiscreteExtremeCompactType j) =>
          f (planeDiscreteExtremeBasis l hl 0)) hz
      simpa using h
    exact (planeDiscreteExtremeBasis l hl).linearIndependent.ne_zero 0
      (e.symm.toLinearEquiv.injective (by simpa using hb))

end ClassicalFPP.SectionFour.RealPlane
