import AlgebraicFPP.Symplectic.CyclicForm
import ClassicalFPP.RetainedLieResults

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CyclicSpace
open Oscillator RationalComodule

attribute [local instance 100] LieRing.ofAssociativeRing
variable {g₀ : Type} [LieRing g₀] [LieAlgebra ℝ g₀] {σ : Type} [Fintype σ]
  (ρ : (ℂ ⊗[ℝ] g₀) →ₗ⁅ℂ⁆ Module.End ℂ (MvPolynomial σ ℂ))
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "P" => MvPolynomial σ ℂ
local notation "W" => LinearMap.range (orbit ρ 1)

omit [Fintype σ] in
theorem stable_complexification (S : Submodule ℂ P)
    (hs : ∀ x : g₀, ∀ p ∈ S, ρ (1 ⊗ₜ[ℝ] x) p ∈ S) :
    ∀ y : 𝔤, ∀ p ∈ S, ρ y p ∈ S := by
  intro y p hp
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero, LinearMap.zero_apply]; exact S.zero_mem
  | add x y hx hy => rw [map_add, LinearMap.add_apply]; exact S.add_mem hx hy
  | tmul z x =>
    rw [show z ⊗ₜ[ℝ] x = z • ((1 : ℂ) ⊗ₜ[ℝ] x) from by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, LinearMap.smul_apply]
    exact S.smul_mem z (hs x p hp)

/-- Infinitesimal unitarity on the real form is equivalent to adjunction
with respect to conjugation on the complexified Lie algebra. -/
theorem conjugate_adjoint
    (h : ∀ (x : g₀) p q, form (ρ (1 ⊗ₜ[ℝ] x) p) q = -form p (ρ (1 ⊗ₜ[ℝ] x) q))
    (Y : 𝔤) (p q : W) :
    restrictedForm ρ (action ρ 1 (complexificationConjugation g₀ Y) p) q +
    restrictedForm ρ p (action ρ 1 Y q) = 0 := by
  induction Y using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply, add_zero]
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply]
    rw [add_add_add_comm, hx, hy, add_zero]
  | tmul z x =>
    have he (a : ℂ) : a ⊗ₜ[ℝ] x = a • ((1 : ℂ) ⊗ₜ[ℝ] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [complexificationConjugation_tmul, he (conj z), he z]
    simp only [map_smul, LinearMap.smul_apply, map_smulₛₗ, Complex.conj_conj,
      ← smul_add, restrictedForm_skew ρ _ (h x), smul_zero]

end ClassicalFPP.CyclicSpace
