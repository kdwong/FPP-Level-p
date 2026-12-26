import ClassicalFPP.SectionSevenSignGroup

/-! Character and multiplicity on the residual-spin space of Lemma 7.1. -/

noncomputable section
open scoped Classical
open Module Representation
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ClassicalFPP.SectionSeven

variable {c d : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] {ρ : Representation ℂ (Signs c) W}

/-- Clifford covariance on the multiplicity space of the residual spin.
For an odd row use a single Clifford generator. When both rows are
even use a product of two generators of the same row. The full change
then acts by the product of the two volume scalars. -/
structure AxisSpin (d : ℕ) (ρ : Representation ℂ (Signs c) W) : Prop where
  size : 0 < c
  residual : d = 0 ∨ d % 2 = 1
  dimension : finrank ℂ W * spinDimension d = spinDimension (c+d) * spinDimension c
  single : d ≠ 0 ∨ c % 2 = 1 → ∀ i : Fin c, ∃ C : W ≃ₗ[ℂ] W,
    ∀ s : Signs c, ∀ w, C (ρ s w) = ((s.val i).val : ℂ) • ρ s (C w)
  double : d = 0 → c % 2 = 0 → ∀ i j : Fin c, i ≠ j → ∃ C : W ≃ₗ[ℂ] W,
    ∀ s : Signs c, ∀ w, C (ρ s w) = (((s.val i * s.val j).val : ℤ) : ℂ) • ρ s (C w)
  volume : d = 0 → ∀ h : c % 2 = 0, ∃ z : ℂ, ρ (allMinus h) = z • (1 : End ℂ W)

namespace AxisSpin

variable (A : AxisSpin d ρ)

omit [FiniteDimensional ℂ W] in
private theorem trace_zero {s : Signs c} (C : W ≃ₗ[ℂ] W)
    (h : ∀ w, C (ρ s w) = -ρ s (C w)) : ρ.character s = 0 := by
  have ht := LinearMap.trace_conj' (ρ s) C
  have hc : C.conj (ρ s) = -ρ s := by
    ext w
    change C (ρ s (C.symm w)) = -ρ s w
    rw [h, C.apply_symm_apply]
  rw [hc, map_neg] at ht
  exact neg_eq_self.mp ht

include A

theorem odd_character (he : d ≠ 0 ∨ c % 2 = 1) (s : Signs c) :
    ρ.character s = if s = 1 then (Nat.card (Signs c) : ℂ) else 0 := by
  split
  · next h => rw [h, char_one, (spin_dimension_count A.size A.residual A.dimension).1 he]
  next h =>
    obtain ⟨i, hi⟩ := flipped h
    obtain ⟨C, hC⟩ := A.single he i
    exact trace_zero C (fun w ↦ by rw [hC, hi]; simp)

theorem even_character (hd : d = 0) (he : c % 2 = 0)
    {z : ℂ} (hz : ρ (allMinus he) = z • (1 : End ℂ W)) (s : Signs c) :
    ρ.character s = (Nat.card (Signs c) : ℂ) / 2 *
      ((if s = 1 then 1 else 0) + (if s = allMinus he then z else 0)) := by
  have ht : (Nat.card (Signs c) : ℂ) / 2 = finrank ℂ W := by
    rw [← (spin_dimension_count A.size A.residual A.dimension).2 hd he]
    simp
  rw [ht]
  by_cases h : s = 1
  · simp [h, (allMinus_ne A.size he).symm]
  by_cases h' : s = allMinus he
  · rw [if_neg h, if_pos h', h']
    simp [character, hz, mul_comm]
  obtain ⟨i, hi⟩ := flipped h
  obtain ⟨j, hj⟩ := unflipped he h'
  have hn : i ≠ j := by
    rintro rfl
    rw [hi] at hj
    exact absurd (congrArg Units.val hj) (by norm_num)
  obtain ⟨C, hC⟩ := A.double hd he i j hn
  rw [if_neg h, if_neg h', add_zero, mul_zero]
  exact trace_zero C (fun w ↦ by rw [hC, hi, hj]; simp)

omit A [FiniteDimensional ℂ W] in
private theorem full_scalar {χ : Signs c →* ℤˣ}
    [Nontrivial (IntertwiningMap (signLine χ) ρ)]
    {z : ℂ} {s : Signs c} (hz : ρ s = z • (1 : End ℂ W)) :
    z = ((χ s).val : ℂ) := by
  obtain ⟨T, hT⟩ := exists_ne (0 : IntertwiningMap (signLine χ) ρ)
  have h : ∃ w, T w ≠ 0 := by
    by_contra! hn
    exact hT (IntertwiningMap.ext (LinearMap.ext hn))
  obtain ⟨w, hw⟩ := h
  have ht := T.isIntertwining' s
  have he := LinearMap.congr_fun ht w
  change T (((χ s).val : ℂ) • w) = ρ s (T w) at he
  rw [map_smul, hz, LinearMap.smul_apply, End.one_apply] at he
  exact (smul_left_injective ℂ hw he).symm

/-- Every sign character with the specified full-subset scalar occurs
once. In the other signatures every character occurs once. -/
theorem permitted (χ : Signs c →* ℤˣ) (hp : d = 0 → ∀ h : c % 2 = 0,
    ρ (allMinus h) = ((χ (allMinus h)).val : ℂ) • (1 : End ℂ W)) :
    finrank ℂ (IntertwiningMap (signLine χ) ρ) = 1 := by
  let : Fintype (Signs c) := Fintype.ofFinite _
  have hN : (Nat.card (Signs c) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let : Invertible (Nat.card (Signs c) : ℂ) := invertibleOfNonzero hN
  suffices hh : (finrank ℂ (IntertwiningMap (signLine χ) ρ) : ℂ) = 1 by
    exact_mod_cast hh
  rw [← card_inv_mul_sum_char_mul_char_eq_finrank]
  suffices hsum : ∑ g : Signs c, ρ.character g * (signLine χ).character g⁻¹ =
      (Nat.card (Signs c) : ℂ) by rw [hsum, inv_mul_cancel₀ hN]
  by_cases he : d ≠ 0 ∨ c % 2 = 1
  · simp [A.odd_character he, ite_mul, signLine_char]
  have h : c % 2 = 0 := by omega
  have hd : d = 0 := by omega
  have hχ : ((χ (allMinus h)).val : ℂ) * ((χ (allMinus h)).val : ℂ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  simp_rw [A.even_character hd h (hp hd h), signs_inv, signLine_char,
    mul_add, add_mul, Finset.sum_add_distrib]
  simp [mul_ite, ite_mul, mul_assoc, hχ]

theorem multiplicity_one (χ : Signs c →* ℤˣ)
    [Nontrivial (IntertwiningMap (signLine χ) ρ)] :
    finrank ℂ (IntertwiningMap (signLine χ) ρ) = 1 := by
  apply A.permitted
  intro hd h
  obtain ⟨z, hz⟩ := A.volume hd h
  exact (full_scalar (χ := χ) hz) ▸ hz

end AxisSpin
end ClassicalFPP.SectionSeven
