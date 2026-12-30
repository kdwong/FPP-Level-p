import AlgebraicFPP.SymmetricPlanes
import AlgebraicFPP.SpectrumLines
import ClassicalFPP.SectionSixExponentMultiplicity

/-! The signed exponents in Lemma 6.3. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2800

namespace ClassicalFPP.SectionSix.IntegralDatum

variable {J : Type*} [Fintype J] {c v : J → ℝ} (R : IntegralDatum)

private theorem fixed_multiplicity (z : ℝ) :
    (∑ j : Fin (R.d / 2), if fixedCoordinate (R.d % 2) j.val = z then (1 : ℕ) else 0) ≤ 1 := by
  rw [Finset.sum_boole, Nat.cast_id]
  refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
  have eq := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
  unfold fixedCoordinate at eq
  exact Fin.ext (Nat.cast_injective (R := ℝ) (add_left_cancel eq))

variable (hc : ∀ f : ℝ → ℕ, (∑ i, f (R.contents i)) = ∑ j, f (c j))

include hc in
theorem plane_multiplicity (z : ℝ) (hz : z ≠ 0) :
    (∑ j, if c j = z then (1 : ℕ) else 0) ≤
      2 * (∑ i, if R.center i = z then (1 : ℕ) else 0) + 1 := by
  rw [← hc (fun x ↦ if x = z then 1 else 0), two_mul]
  simp only [Index, contents, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    hz.symm, if_false, Finset.sum_const_zero, zero_add]
  exact Nat.add_le_add_left (R.fixed_multiplicity z) _

include hc in
private theorem zero_multiplicity :
    (∑ j, if c j = 0 then (1 : ℕ) else 0) = Fintype.card (Fin R.f) +
      (∑ j : Fin (R.d / 2), if fixedCoordinate (R.d % 2) j.val = 0 then (1 : ℕ) else 0) := by
  rw [← hc (fun x ↦ if x = 0 then 1 else 0)]
  have hn (i : Fin R.r) : R.center i ≠ 0 := (R.center_bounds i).1.ne'
  simp only [Index, contents, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    hn, if_true, if_false, mul_zero, Finset.sum_const_zero, zero_add,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  rfl

include hc in
/-- Suppose the compact labels have the multiplicities of Lemma 6.3.
The differences at every positive content occur in opposite pairs.
If the fixed string contains zero, one parameter at content zero must
vanish. These conditions suffice for the full multiset of exponents. -/
theorem exponents_of_symmetry
    (hs : SymmetricDifferences c (fun j ↦ v j - c j))
    (hz : R.d % 2 = 0 → 0 < R.d → ∃ j, c j = 0 ∧ v j = 0) :
    ∃ (x : Fin R.f → ℝ) (y : Fin R.r → ℝ), (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ y i) ∧
      ∀ F : ℝ → ℝ → ℕ, (∀ z, F z 0 = 0) →
        (∑ i, F 0 (x i)) + (∑ i, (F (R.center i) (y i) + F (R.center i) (-y i))) =
          ∑ j, F (c j) (splitDifference (c j) (v j)) := by
  obtain ⟨y,hy,hplanes⟩ := hs.planes R.center (R.plane_multiplicity hc)
  have hlines : Fintype.card (Fin R.f) < (∑ j, if c j = 0 then (1 : ℕ) else 0) →
      ∃ j, c j = 0 ∧ v j = 0 := by
    intro h
    rw [R.zero_multiplicity hc] at h
    by_cases h₀ : ∃ j : Fin (R.d / 2), fixedCoordinate (R.d % 2) j.val = 0
    · obtain ⟨j,hj⟩ := h₀
      unfold fixedCoordinate at hj
      have hmod : R.d % 2 = 0 := by
        by_contra hn
        have hp : (0 : ℝ) < (R.d % 2 : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hn
        have hp' : 0 < ((R.d % 2 : ℕ) : ℝ) / 2 + j.val := by positivity
        exact hp'.ne' hj
      exact hz hmod (by have := j.isLt; omega)
    have h₀ := not_exists.mp h₀
    simp only [h₀, if_false, Finset.sum_const_zero, add_zero, lt_self_iff_false] at h
  obtain ⟨x,hx,hx'⟩ := assign_line_exponents c v (Fin R.f)
    (by rw [R.zero_multiplicity hc]; exact Nat.add_le_add_left (R.fixed_multiplicity 0) _) hlines
  refine ⟨x,y,hx,hy,fun F hF ↦ ?_⟩
  rw [hx' (F 0) (hF 0), hplanes F hF, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : c j = 0 <;> simp [splitDifference, h]

end ClassicalFPP.SectionSix.IntegralDatum
