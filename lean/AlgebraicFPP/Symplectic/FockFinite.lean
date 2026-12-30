import AlgebraicFPP.Symplectic.FockEuler

noncomputable section
open MvPolynomial Module
open scoped ComplexConjugate BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 320000
namespace ClassicalFPP.Oscillator

variable {σ : Type} [Fintype σ]
local notation "P" => MvPolynomial σ ℂ

theorem degree_of_eigenvector {p : P} {c : ℂ} (h : euler σ p = c • p)
    {m : σ →₀ ℕ} (hm : coeff m p ≠ 0) : (m.degree : ℂ) = c := by
  have he := congrArg (coeff m) h
  rw [coeff_euler, coeff_smul, smul_eq_mul, ← Finsupp.degree_eq_sum] at he
  exact mul_right_cancel₀ hm he

/-- Each eigenspace of the Euler operator lies in one homogeneous component. -/
theorem eigen_homogeneous (c : ℂ) :
    ∃ n : ℕ, ∀ p : P, euler σ p = c • p → p ∈ homogeneousSubmodule σ ℂ n := by
  by_cases he : ∃ n : ℕ, (n : ℂ) = c
  · obtain ⟨n,rfl⟩ := he
    refine ⟨n, fun p hp ↦ ?_⟩
    rw [mem_homogeneousSubmodule]
    intro m hm
    change Finsupp.weight (fun _ : σ ↦ (1 : ℕ)) m = n
    rw [← Finsupp.degree_eq_weight_one]
    exact Nat.cast_injective (R := ℂ) (degree_of_eigenvector hp hm)
  refine ⟨0, fun p hp ↦ ?_⟩
  rw [mem_homogeneousSubmodule]
  intro m hm
  exact (he ⟨m.degree, degree_of_eigenvector hp hm⟩).elim

theorem finite_of_euler_scalar {V : Type*} [AddCommGroup V] [Module ℂ V]
    (i : V →ₗ[ℂ] P) (hi : Function.Injective i) (c : ℂ)
    (he : ∀ v, euler σ (i v) = c • i v) : FiniteDimensional ℂ V := by
  obtain ⟨n, hn⟩ := eigen_homogeneous (σ := σ) c
  let L := homogeneousSubmodule σ ℂ n
  let : Module.Finite ℂ L := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg σ ℂ n)
  exact FiniteDimensional.of_injective (i.codRestrict L (fun v ↦ hn _ (he v)))
    (fun _ _ h ↦ hi (congrArg Subtype.val h))

end ClassicalFPP.Oscillator
