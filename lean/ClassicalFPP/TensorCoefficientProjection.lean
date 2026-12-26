import ClassicalFPP.SectionFiveTensorHighest
import ClassicalFPP.IndependentSignedTensorSum
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-! Nonvanishing of orthogonal projections from a prescribed tensor coefficient. -/

noncomputable section
open scoped TensorProduct InnerProductSpace
set_option autoImplicit false

namespace ClassicalFPP

variable {M E : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  [FiniteDimensional ℂ M] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Contraction with the Hermitian dual of a vector computes the inner
product with its pure tensor. -/
theorem tensorDualHom_inner (u : M) (v : E) (t : M ⊗[ℂ] E) :
    ⟪u ⊗ₜ[ℂ] v, t⟫_ℂ =
      ⟪v, SectionFive.tensorDualHomLinearEquiv M E t (innerₛₗ ℂ u)⟫_ℂ := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    simp only [inner_add_right, map_add, LinearMap.add_apply, ha, hb]
  | tmul m e =>
    simp only [TensorProduct.inner_tmul, SectionFive.tensorDualHomLinearEquiv_tmul,
      inner_smul_right, innerₛₗ_apply_apply, mul_comm]

/-- A self-adjoint projection fixing a tensor cannot annihilate a pure
tensor with a nonzero prescribed coefficient in that tensor. -/
theorem tensor_projection_ne_zero_of_coefficient
    (P : M ⊗[ℂ] E →ₗ[ℂ] M ⊗[ℂ] E)
    (hP : ∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ)
    (u : M) (v : E) (hv : v ≠ 0) (t : M ⊗[ℂ] E) (ht : P t = t)
    (hc : SectionFive.tensorDualHomLinearEquiv M E t (innerₛₗ ℂ u) = v) :
    P (u ⊗ₜ[ℂ] v) ≠ 0 := by
  intro hz
  have he := hP (u ⊗ₜ[ℂ] v) t
  rw [hz, inner_zero_left, ht, tensorDualHom_inner, hc] at he
  exact hv (inner_self_eq_zero.mp he.symm)

/-- Distinct large-row axes prevent cancellation of the projected local
coefficient once the highest tensor has the prescribed coefficient. -/
theorem independentSignedTensorSum_projection_ne_zero_of_coefficient
    {A I : Type*} [DecidableEq A] [DecidableEq I]
    (e : I ↪ A) (S : Finset I) (u v : I → M ⊗[ℂ] E)
    (P : M ⊗[ℂ] E →ₗ[ℂ] M ⊗[ℂ] E)
    (hP : ∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ)
    (i : I) (hi : i ∈ S) (a : M) (b : E) (hb : b ≠ 0)
    (hu : u i = a ⊗ₜ[ℂ] b) (t : M ⊗[ℂ] E) (ht : P t = t)
    (hc : SectionFive.tensorDualHomLinearEquiv M E t (innerₛₗ ℂ a) = b) :
    TensorProduct.map (LinearMap.id : (A ⊕ A → ℂ) →ₗ[ℂ] _) P
      (independentSignedTensorSum (K := ℂ) e S u v) ≠ 0 := by
  apply independentSignedTensorSum_projection_ne_zero (K := ℂ) e S u v P i hi
  rw [hu]
  exact tensor_projection_ne_zero_of_coefficient P hP a b hb t ht hc

end ClassicalFPP
