import ClassicalFPP.PolynomialCycleRank
import ClassicalFPP.HermitianHomologySpecialization

noncomputable section

open CategoryTheory Polynomial Matrix

namespace ClassicalFPP

universe u

variable {I : ℕ → Type u} [∀ j, Fintype (I j)]

/-- The differential obtained by evaluating a polynomial family of finite
cochain spaces at a real parameter. -/
private def differentialAt (M : ∀ j, Matrix (I (j + 1)) (I j) ℝ[X])
    (t : ℝ) (j : ℕ) : (I j → ℝ) →ₗ[ℝ] (I (j + 1) → ℝ) :=
  ((M j).map (evalRingHom t)).mulVecLin

/-- Exactness outside the middle degree fixes the rank of the middle
differential. Hence nonnegativity on nearby cycles specializes to cycles
at zero. No continuity assumption on a representation is used. -/
theorem polynomial_middle_cycle_nonnegative_of_exactness
    (M : ∀ j, Matrix (I (j + 1)) (I j) ℝ[X])
    (B : Matrix (I s) (I s) ℝ[X]) {n : ℕ} (hsn : s ≤ n)
    (h : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ t < ε ∧
      (0 < s →
        (differentialAt M 0 0).ker = ⊥ ∧ (differentialAt M t 0).ker = ⊥) ∧
      differentialAt M 0 n = 0 ∧ differentialAt M t n = 0 ∧
      (∀ j, j + 1 ≤ n → j + 1 ≠ s →
        (differentialAt M 0 j).range = (differentialAt M 0 (j + 1)).ker ∧
        (differentialAt M t j).range = (differentialAt M t (j + 1)).ker) ∧
      (∀ x : I s → ℝ, (M s).map (evalRingHom t) *ᵥ x = 0 →
        0 ≤ x ⬝ᵥ (B.map (evalRingHom t) *ᵥ x)))
    (v : I s → ℝ) (hv : (M s).map (evalRingHom 0) *ᵥ v = 0) :
    0 ≤ v ⬝ᵥ (B.map (evalRingHom 0) *ᵥ v) := by
  apply polynomial_cycle_pairing_nonnegative_of_rank_le (M s) B (fun ε hε ↦ ?_) v hv
  obtain ⟨t, ht, hte, h₀, hn₀, hnt, hex, hpos⟩ := h ε hε
  have hr := differentialRanks_eq_of_exact_off_degree
    (K := ℝ) (fun j ↦ I j → ℝ)
    (differentialAt M 0) (differentialAt M t) hsn h₀ ⟨hn₀, hnt⟩ hex s hsn
  exact ⟨t, ht, hte, hr.symm.le, hpos⟩

/-- The specialization criterion applies to the Hermitian form on the
actual middle homology of a complex short exact at neighboring degrees. -/
theorem polynomial_middle_cohomology_positive_of_exactness
    (M : ∀ j, Matrix (I (j + 1)) (I j) ℝ[X])
    (B : Matrix (I s) (I s) ℝ[X]) {n : ℕ} (hsn : s ≤ n)
    (h : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ t < ε ∧
      (0 < s →
        (differentialAt M 0 0).ker = ⊥ ∧ (differentialAt M t 0).ker = ⊥) ∧
      differentialAt M 0 n = 0 ∧ differentialAt M t n = 0 ∧
      (∀ j, j + 1 ≤ n → j + 1 ≠ s →
        (differentialAt M 0 j).range = (differentialAt M 0 (j + 1)).ker ∧
        (differentialAt M t j).range = (differentialAt M t (j + 1)).ker) ∧
      (∀ x : I s → ℝ, (M s).map (evalRingHom t) *ᵥ x = 0 →
        0 ≤ x ⬝ᵥ (B.map (evalRingHom t) *ᵥ x)))
    (S : ShortComplex (ModuleCat ℂ))
    (b : S.X₂ →ₗ⋆[ℂ] S.X₂ →ₗ[ℂ] ℂ) (hb : b.IsSymm)
    (e : S.X₁ →ₗ⋆[ℂ] S.X₃ →ₗ[ℂ] ℂ)
    (hadj : ∀ x z, b (S.f x) z = e x (S.g z))
    (hcoord : ∀ z : LinearMap.ker S.g.hom, ∃ v : I s → ℝ,
      (M s).map (evalRingHom 0) *ᵥ v = 0 ∧
      (b z.val z.val).re = v ⬝ᵥ (B.map (evalRingHom 0) *ᵥ v))
    (hnd : (homologyHermitianForm S b hb e hadj).Nondegenerate) :
    ∀ x : S.homology, x ≠ 0 →
      0 < (homologyHermitianForm S b hb e hadj x x).re := by
  apply homologyHermitianForm_positive_of_polynomial_cycles
    S b hb e hadj (M s) B (fun ε hε ↦ ?_) hcoord hnd
  obtain ⟨t, ht, hte, h₀, hn₀, hnt, hex, hpos⟩ := h ε hε
  have hr := differentialRanks_eq_of_exact_off_degree
    (K := ℝ) (fun j ↦ I j → ℝ)
    (differentialAt M 0) (differentialAt M t) hsn h₀ ⟨hn₀, hnt⟩ hex s hsn
  exact ⟨t, ht, hte, hr.symm.le, hpos⟩

end ClassicalFPP
