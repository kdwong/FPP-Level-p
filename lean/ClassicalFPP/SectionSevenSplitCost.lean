import ClassicalFPP.SectionSevenSpinCost

/-! The two invariant scales in split rank two. Within a fixed
central character the sum and difference of the two coordinates
have fixed parities. -/

noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
namespace ClassicalFPP.SectionSeven

variable {V : Type} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (u v : V)

theorem parity_square_le {a b : ℝ} (ha : |a| ≤ 1) (h : ∃ m : ℤ, b = a + 2 * (m : ℝ)) :
    a ^ 2 ≤ b ^ 2 := by
  obtain ⟨m,rfl⟩ := h
  apply sq_le_sq.mpr
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · have hn : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    exact ha.trans (le_trans (by linarith [(le_abs_self a).trans ha]) (neg_le_abs _))
  · simp
  have hp : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  exact ha.trans (le_trans (by linarith [(neg_le_abs a).trans ha]) (le_abs_self _))

theorem two_plane_norm (hs : B.IsSymm) (he : B u u = B v v) (x y : ℝ) :
    4 * B (x • u + y • v) (x • u + y • v) =
      (x + y)^2 * B (u + v) (u + v) + (x - y)^2 * B (u - v) (u - v) := by
  simp only [map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,hs.eq v u,he]
  ring

theorem two_plane_cost_le (hs : B.IsSymm) (he : B u u = B v v)
    (hp : ∀ w, w ≠ 0 → 0 < B w w) {x y z w : ℝ}
    (hx : |x| = 1/2) (hy : |y| = 1/2)
    (h₁ : ∃ m : ℤ, z + w = (x + y) + 2 * (m : ℝ))
    (h₂ : ∃ m : ℤ, z - w = (x - y) + 2 * (m : ℝ)) :
    B (x • u + y • v) (x • u + y • v) ≤ B (z • u + w • v) (z • u + w • v) := by
  have h (s : V) : 0 ≤ B s s := by
    by_cases ht : s = 0
    · simp [ht]
    exact (hp s ht).le
  apply (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 4)).mp
  rw [two_plane_norm B u v hs he, two_plane_norm B u v hs he]
  exact add_le_add
    (mul_le_mul_of_nonneg_right
      (parity_square_le ((abs_add_le x y).trans (by rw [hx,hy]; norm_num)) h₁) (h _))
    (mul_le_mul_of_nonneg_right
      (parity_square_le ((abs_sub x y).trans (by rw [hx,hy]; norm_num)) h₂) (h _))

end ClassicalFPP.SectionSeven
