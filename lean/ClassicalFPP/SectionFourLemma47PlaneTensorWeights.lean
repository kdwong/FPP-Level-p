import ClassicalFPP.SectionFourPlaneDiscreteRationalCompactPoints
import ClassicalFPP.TensorFactorWeights

/-! Detection of the plane degrees in a tensor product with a discrete plane. -/

noncomputable section

open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

open RealPlane

/-- Integral powers distinguish the characters of the complex circle torus. -/
theorem lemma47_complexPowerCharacter_exponents (a b : ℤ)
    (h : ∀ z : ℂˣ, ((z ^ a).val : ℂ) = (z ^ b).val) : a = b := by
  let z : ℂˣ := Units.mk0 2 (by norm_num)
  have e := h z
  simp only [Units.val_zpow_eq_zpow_val] at e
  change ((2 : ℂ) ^ a) = (2 : ℂ) ^ b at e
  have er : ((2 : ℝ) ^ a) = (2 : ℝ) ^ b := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_zpow, Complex.ofReal_ofNat] using e
  exact (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective er

/-- A nonzero tensor with a plane character of nonnegative degree is
supported at one of the nonnegative degrees of the discrete plane. -/
theorem lemma47_discretePlane_tensor_weight {V : Type*} [AddCommGroup V] [Module ℂ V]
    (k : ℕ) (hk : 0 < k) (a : ℤ) (ha : 0 ≤ a)
    (t : planeDiscreteCarrier ⊗[ℂ] V) (ht : t ≠ 0)
    (he : ∀ z : ℂˣ, TensorProduct.map
      (atPoint (planeOrthogonalDiagonalPoint z) (planeDiscreteRationalCompact k hk))
      LinearMap.id t = ((z ^ a).val : ℂ) • t) :
    ∃ r : ℕ, a = (k : ℤ) + 2 * (r : ℤ) := by
  let b : Module.Basis (Bool × ℕ) ℂ planeDiscreteCarrier := Finsupp.basisSingleOne
  let χ (z : ℂˣ) (i : Bool × ℕ) : ℂ :=
    (if i.1 then (z : ℂ) else (↑(z⁻¹) : ℂ)) ^ (k + 2 * i.2)
  obtain ⟨⟨s, r⟩, h⟩ := tensorFactor_eigenvalues_left b
    (fun z ↦ atPoint (planeOrthogonalDiagonalPoint z) (planeDiscreteRationalCompact k hk)) χ
    (fun z ↦ ((z ^ a).val : ℂ))
    (fun z i ↦ planeDiscreteRationalCompact_diagonal_basis k hk z i.1 i.2) t ht he
  cases s
  · have hd : -((k + 2 * r : ℕ) : ℤ) = a := by
      apply lemma47_complexPowerCharacter_exponents
      intro z
      rw [zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, ← inv_pow]
      simpa only [χ, if_false, Bool.false_eq_true, Units.val_inv_eq_inv_val] using h z
    omega
  · have hd : ((k + 2 * r : ℕ) : ℤ) = a := by
      apply lemma47_complexPowerCharacter_exponents
      intro z
      rw [zpow_natCast, Units.val_pow_eq_pow_val]
      exact h z
    exact ⟨r, by omega⟩

/-- A tensor of the least positive plane degree has its plane factor on
the prescribed positive lowest line. -/
theorem lemma47_discretePlane_tensor_lowest_line {V : Type*} [AddCommGroup V] [Module ℂ V]
    (k : ℕ) (hk : 0 < k) (t : planeDiscreteCarrier ⊗[ℂ] V)
    (he : ∀ z : ℂˣ, TensorProduct.map
      (atPoint (planeOrthogonalDiagonalPoint z) (planeDiscreteRationalCompact k hk))
      LinearMap.id t = ((z : ℂ) ^ k) • t) :
    ∃ y : V, t = planeDiscreteBasis true 0 ⊗ₜ[ℂ] y := by
  let b : Module.Basis (Bool × ℕ) ℂ planeDiscreteCarrier := Finsupp.basisSingleOne
  let χ (z : ℂˣ) (i : Bool × ℕ) : ℂ :=
    (if i.1 then (z : ℂ) else (↑(z⁻¹) : ℂ)) ^ (k + 2 * i.2)
  refine tensorFactor_eigenline_left b
    (fun z ↦ atPoint (planeOrthogonalDiagonalPoint z) (planeDiscreteRationalCompact k hk)) χ
    (fun z ↦ (z : ℂ) ^ k) (true, 0)
    (fun z i ↦ planeDiscreteRationalCompact_diagonal_basis k hk z i.1 i.2) ?_ t he
  rintro ⟨s, d⟩ h
  cases s
  · have hd : -((k + 2 * d : ℕ) : ℤ) = (k : ℤ) := by
      apply lemma47_complexPowerCharacter_exponents
      intro z
      rw [zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, ← inv_pow,
        zpow_natCast, Units.val_pow_eq_pow_val]
      simpa only [χ, if_false, Bool.false_eq_true, Units.val_inv_eq_inv_val] using h z
    omega
  · have hd : ((k + 2 * d : ℕ) : ℤ) = (k : ℤ) := by
      apply lemma47_complexPowerCharacter_exponents
      intro z
      rw [zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
      exact h z
    have : d = 0 := by omega
    subst d
    rfl

end ClassicalFPP.SectionFour
