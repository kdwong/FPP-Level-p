import ClassicalFPP.ComplexRealMatrixRank
import ClassicalFPP.HermitianHomologySpecialization

noncomputable section

open CategoryTheory Polynomial Matrix

namespace ClassicalFPP

universe u

variable {I : ℕ → Type u} [∀ j, Fintype (I j)]

private def complexDifferentialAt
    (M : ∀ j, Matrix (I (j + 1)) (I j) ℂ[X])
    (t : ℂ) (j : ℕ) : (I j → ℂ) →ₗ[ℂ] (I (j + 1) → ℂ) :=
  ((M j).map (evalRingHom t)).mulVecLin

/-- Exactness away from the middle degree for a complex polynomial cochain
family, together with nonnegative nearby cycle pairings, makes the
nondegenerate Hermitian form on its special middle homology positive. -/
theorem complex_polynomial_middle_homology_positive
    (M : ∀ j, Matrix (I (j + 1)) (I j) ℂ[X])
    (B : Matrix (Sum (I s) (I s)) (Sum (I s) (I s)) ℝ[X])
    {n : ℕ} (hsn : s ≤ n)
    (h : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ t < ε ∧
      (0 < s →
        (complexDifferentialAt M 0 0).ker = ⊥ ∧
        (complexDifferentialAt M (t : ℂ) 0).ker = ⊥) ∧
      complexDifferentialAt M 0 n = 0 ∧
      complexDifferentialAt M (t : ℂ) n = 0 ∧
      (∀ j, j + 1 ≤ n → j + 1 ≠ s →
        (complexDifferentialAt M 0 j).range =
          (complexDifferentialAt M 0 (j + 1)).ker ∧
        (complexDifferentialAt M (t : ℂ) j).range =
          (complexDifferentialAt M (t : ℂ) (j + 1)).ker) ∧
      (∀ x : Sum (I s) (I s) → ℝ,
        ((polynomialMatrixReal (M s)).map (evalRingHom t)) *ᵥ x = 0 →
          0 ≤ x ⬝ᵥ (B.map (evalRingHom t) *ᵥ x)))
    (S : ShortComplex (ModuleCat ℂ))
    (b : S.X₂ →ₗ⋆[ℂ] S.X₂ →ₗ[ℂ] ℂ) (hb : b.IsSymm)
    (e : S.X₁ →ₗ⋆[ℂ] S.X₃ →ₗ[ℂ] ℂ)
    (hadj : ∀ x z, b (S.f x) z = e x (S.g z))
    (hcoord : ∀ z : LinearMap.ker S.g.hom,
      ∃ v : Sum (I s) (I s) → ℝ,
        ((polynomialMatrixReal (M s)).map (evalRingHom 0)) *ᵥ v = 0 ∧
        (b z.val z.val).re = v ⬝ᵥ (B.map (evalRingHom 0) *ᵥ v))
    (hnd : (homologyHermitianForm S b hb e hadj).Nondegenerate) :
    ∀ x : S.homology, x ≠ 0 →
      0 < (homologyHermitianForm S b hb e hadj x x).re := by
  apply homologyHermitianForm_positive_of_polynomial_cycles
    S b hb e hadj (polynomialMatrixReal (M s)) B (fun ε hε ↦ ?_) hcoord hnd
  obtain ⟨t, ht, hte, h₀, hn₀, hnt, hex, hpos⟩ := h ε hε
  have hr := differentialRanks_eq_of_exact_off_degree
    (K := ℂ) (fun j ↦ I j → ℂ)
    (complexDifferentialAt M 0) (complexDifferentialAt M (t : ℂ))
    hsn h₀ ⟨hn₀, hnt⟩ hex s hsn
  refine ⟨t, ht, hte, ?_, hpos⟩
  rw [polynomialMatrixReal_rank_eval, polynomialMatrixReal_rank_eval]
  exact Nat.mul_le_mul_left 2 hr.symm.le

end ClassicalFPP
