import ClassicalFPP.TensorCoefficientProjection

/-! Nonzero Cartan projections with an arbitrary nonzero coefficient normalization. -/

noncomputable section
open scoped TensorProduct InnerProductSpace
set_option autoImplicit false

namespace ClassicalFPP

variable {M E : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  [FiniteDimensional ℂ M] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A nonzero scalar in the prescribed highest coefficient does not affect
nonvanishing of the original pure tensor's self-adjoint projection. -/
theorem tensor_projection_ne_zero_of_scaled_coefficient
    (P : M ⊗[ℂ] E →ₗ[ℂ] M ⊗[ℂ] E)
    (hP : ∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ)
    (u : M) (v : E) (hv : v ≠ 0) (c : ℂ) (hc : c ≠ 0)
    (t : M ⊗[ℂ] E) (ht : P t = t)
    (hcoeff : SectionFive.tensorDualHomLinearEquiv M E t (innerₛₗ ℂ u) = c • v) :
    P (u ⊗ₜ[ℂ] v) ≠ 0 := by
  have hn := tensor_projection_ne_zero_of_coefficient P hP u (c • v)
    (smul_ne_zero hc hv) t ht hcoeff
  intro hz
  apply hn
  rw [TensorProduct.tmul_smul, map_smul, hz, smul_zero]

theorem independentSignedTensorSum_projection_ne_zero_of_scaled_coefficient
    {A I : Type*} [DecidableEq A] [DecidableEq I]
    (e : I ↪ A) (S : Finset I) (u v : I → M ⊗[ℂ] E)
    (P : M ⊗[ℂ] E →ₗ[ℂ] M ⊗[ℂ] E)
    (hP : ∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ)
    (i : I) (hi : i ∈ S) (a : M) (b : E) (hb : b ≠ 0)
    (hu : u i = a ⊗ₜ[ℂ] b) (t : M ⊗[ℂ] E) (ht : P t = t)
    (c : ℂ) (hc : c ≠ 0)
    (hcoeff : SectionFive.tensorDualHomLinearEquiv M E t (innerₛₗ ℂ a) = c • b) :
    TensorProduct.map (LinearMap.id : (A ⊕ A → ℂ) →ₗ[ℂ] _) P
      (independentSignedTensorSum (K := ℂ) e S u v) ≠ 0 := by
  apply independentSignedTensorSum_projection_ne_zero (K := ℂ) e S u v P i hi
  rw [hu]
  exact tensor_projection_ne_zero_of_scaled_coefficient P hP a b hb c hc t ht hcoeff

end ClassicalFPP
