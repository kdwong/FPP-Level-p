import ClassicalFPP.SphericalMomentsRatio
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Tactic.Linarith

/-! The spectrum in a finite-dimensional space of compact matrix coefficients. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP.SphericalMoments

variable {d : ℝ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {D : Module.End ℂ V} {u : ℕ → V}

theorem eigen_injective (hd : 0 < d) : Function.Injective (eigen d) := by
  have h : StrictMono (fun k : ℕ ↦ (k : ℝ) * (k + d - 1)) := by
    intro a b hab
    have h₁ : (a : ℝ) < b := by exact_mod_cast hab
    have h₂ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    have h₃ : 0 < (a : ℝ) + b + d - 1 := by linarith [Nat.cast_nonneg (α := ℝ) a]
    change (a : ℝ) * (a+d-1) < b * (b+d-1)
    nlinarith [mul_pos (sub_pos.mpr h₁) h₃]
  intro a b he
  apply h.injective
  apply Complex.ofReal_injective
  simpa only [eigen,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sub,
    Complex.ofReal_natCast,Complex.ofReal_one] using he

/-- A family of moments with the compact Laplacian recurrence. -/
def Recurrence (d : ℝ) (D : Module.End ℂ V) (u : ℕ → V) : Prop :=
  ∀ m, D (u m) = eigen d m • (u m - u (m-1))

theorem Recurrence.at_first (hu : Recurrence d D u) {k : ℕ} (h : ∀ j < k, u j = 0) :
    D (u k) = eigen d k • u k := by
  rw [hu k]
  cases k with
  | zero => simp [eigen]
  | succ k => rw [Nat.succ_sub_one,h k (Nat.lt_succ_self k),sub_zero]

/-- The first nonzero moment must have degree bounded in terms of the
finite-dimensional Laplacian alone. -/
theorem finite_bound [FiniteDimensional ℂ V] (hd : 0 < d) (D : Module.End ℂ V) :
    ∃ N : ℕ, ∀ u, Recurrence d D u → (∀ j < N, u j = 0) → ∀ j, u j = 0 := by
  have hf := D.finite_hasEigenvalue.preimage (eigen_injective hd).injOn
  obtain ⟨N,hN⟩ := hf.bddAbove
  refine ⟨N+1,fun u hu hz j ↦ ?_⟩
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_contra hne
    have he : D.HasEigenvalue (eigen d j) :=
      Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (hu.at_first ih),hne⟩
    have hj : j ≤ N := hN (show j ∈ eigen d ⁻¹' {μ | D.HasEigenvalue μ} from he)
    exact hne (hz j (Nat.lt_succ_of_le hj))

end ClassicalFPP.SphericalMoments
