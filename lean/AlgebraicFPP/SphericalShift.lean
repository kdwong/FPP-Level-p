import AlgebraicFPP.SphericalParabolic

/-! Opposite normalized exponents for ordinary induction. -/
noncomputable section
open scoped ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace ClassicalFPP.SectionNine
variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "S" => Equiv.Perm I

/-- Pair the diagonal with the inducing exponent shifted by the
half-sum of the positive restricted roots. -/
def normalizedExponent (d : ℝ) (ν : I → ℝ) (σ : S) (a : I → ℂ) : ℂ :=
  ∑ j, ((ν (σ j) + d * ((n : ℝ)/2 - j.val) : ℝ) : ℂ) * a j

theorem normalizedExponent_conj (d : ℝ) (ν : I → ℝ) (σ : S) {a b : I → ℂ}
    (h : ∀ j, b j = conj (a j)) :
    normalizedExponent d ν σ b = conj (normalizedExponent d ν σ a) := by
  simp only [normalizedExponent,map_sum,map_mul,Complex.conj_ofReal,h]

theorem normalizedExponent_opposite (d : ℝ) {ν : I → ℝ} (h : ∀ j, ν (Fin.rev j) = -ν j)
    (a : I → ℂ) :
    normalizedExponent d ν Fin.revPerm a + normalizedExponent d ν (Equiv.refl _) a =
      ∑ j, ((d * (n - 2 * (j.val : ℝ)) : ℝ) : ℂ) * a j := by
  unfold normalizedExponent
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change ((ν (Fin.rev j) + d * ((n : ℝ)/2 - j.val) : ℝ) : ℂ) * a j +
      ((ν j + d * ((n : ℝ)/2 - j.val) : ℝ) : ℂ) * a j = _
  rw [h,← add_mul,← Complex.ofReal_add]
  congr 2
  ring

end ClassicalFPP.SectionNine
