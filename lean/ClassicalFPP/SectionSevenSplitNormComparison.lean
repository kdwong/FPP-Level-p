import ClassicalFPP.SectionSevenSplitCost

/-! The two signed sums suffice for the split rank-two compact torus. -/

noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace ClassicalFPP.SectionSeven

variable {H : Type} [AddCommGroup H] [Module ℂ H]
    (e : Basis (Fin 1 ⊕ Fin 1) ℂ (Dual ℂ H))

theorem two_plane_expansion (χ : Dual ℂ H) (hχ : ∀ i, (e.repr χ i).im = 0) :
    χ = (e.repr χ (.inl 0)).re • e (.inl 0) + (e.repr χ (.inr 0)).re • e (.inr 0) := by
  simpa only [Fintype.sum_sum_type,Fin.sum_univ_one] using real_basis_expansion e χ hχ

theorem two_plane_eval (χ : Dual ℂ H) (T : H) (s : ℝ)
    (h₁ : e (.inl 0) T = 1) (h₂ : e (.inr 0) T = (s : ℂ)) :
    (χ T).re = (e.repr χ (.inl 0)).re + (e.repr χ (.inr 0)).re * s := by
  have he := LinearMap.congr_fun (e.sum_repr χ) T
  simp only [Fintype.sum_sum_type,Fin.sum_univ_one,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,h₁,h₂,mul_one] at he
  rw [← he,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

theorem split_weight_cost_le (B : LinearMap.BilinForm ℝ (Dual ℂ H))
    (hs : B.IsSymm) (hp : ∀ w, w ≠ 0 → 0 < B w w)
    (he : B (e (.inl 0)) (e (.inl 0)) = B (e (.inr 0)) (e (.inr 0)))
    {χ ψ : Dual ℂ H} (hχ : ∀ i, (e.repr χ i).im = 0) (hψ : ∀ i, (e.repr ψ i).im = 0)
    (half : ∀ i, |(e.repr χ i).re| = 1/2)
    (hcoset : ∀ s : ℝ, s = 1 ∨ s = -1 → ∃ T, e (.inl 0) T = 1 ∧
      e (.inr 0) T = (s : ℂ) ∧ ∃ m : ℤ, ψ T = χ T + 2 * (m : ℂ)) :
    B χ χ ≤ B ψ ψ := by
  have h (s : ℝ) (hs : s = 1 ∨ s = -1) :
      ∃ m : ℤ, (e.repr ψ (.inl 0)).re + (e.repr ψ (.inr 0)).re * s =
        (e.repr χ (.inl 0)).re + (e.repr χ (.inr 0)).re * s + 2 * (m : ℝ) := by
    obtain ⟨T,h₁,h₂,m,hm⟩ := hcoset s hs
    refine ⟨m,?_⟩
    rw [← two_plane_eval e ψ T s h₁ h₂,← two_plane_eval e χ T s h₁ h₂,hm]
    norm_num
  rw [two_plane_expansion e χ hχ, two_plane_expansion e ψ hψ]
  apply two_plane_cost_le B _ _ hs he hp (half _) (half _)
  · simpa only [mul_one] using h 1 (Or.inl rfl)
  simpa only [mul_neg_one,sub_eq_add_neg] using h (-1) (Or.inr rfl)

end ClassicalFPP.SectionSeven
