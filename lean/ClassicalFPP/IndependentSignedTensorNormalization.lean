import ClassicalFPP.IndependentNegativeTensorCoordinate

/-! Noncancellation is independent of the nonzero normalization of either defining axis. -/

noncomputable section
open scoped TensorProduct
set_option autoImplicit false

namespace ClassicalFPP

variable {K A I V W : Type*} [Field K] [DecidableEq A] [DecidableEq I]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The projected signed sum is nonzero precisely when at least one of its
projected coefficients is nonzero. -/
theorem independentSignedTensorSum_projection_ne_zero_iff
    (e : I ↪ A) (S : Finset I) (u v : I → V) (T : V →ₗ[K] W) :
    TensorProduct.map (LinearMap.id : (A ⊕ A → K) →ₗ[K] _) T
      (independentSignedTensorSum (K := K) e S u v) ≠ 0 ↔
      ∃ i ∈ S, T (u i) ≠ 0 ∨ T (v i) ≠ 0 := by
  constructor
  · intro hne
    by_contra hall
    push Not at hall
    apply hne
    rw [independentSignedTensorSum_map]
    unfold independentSignedTensorSum
    apply Finset.sum_eq_zero
    intro i hi
    simp only [(hall i hi).1, (hall i hi).2, TensorProduct.tmul_zero, sub_zero]
  · rintro ⟨i, hi, hu | hv⟩
    · exact independentSignedTensorSum_projection_ne_zero e S u v T i hi hu
    · exact independentSignedTensorSum_projection_ne_zero_of_negative e S u v T i hi hv

/-- A nonzero change of normalization in the negative defining axes
preserves nonvanishing of every projected signed sum. -/
theorem independentSignedTensorSum_projection_ne_zero_scale_negative_iff
    (e : I ↪ A) (S : Finset I) (u v : I → V) (T : V →ₗ[K] W)
    (c : K) (hc : c ≠ 0) :
    TensorProduct.map (LinearMap.id : (A ⊕ A → K) →ₗ[K] _) T
      (independentSignedTensorSum (K := K) e S u (fun i ↦ c • v i)) ≠ 0 ↔
    TensorProduct.map (LinearMap.id : (A ⊕ A → K) →ₗ[K] _) T
      (independentSignedTensorSum (K := K) e S u v) ≠ 0 := by
  rw [independentSignedTensorSum_projection_ne_zero_iff,
    independentSignedTensorSum_projection_ne_zero_iff]
  simp only [map_smul, smul_ne_zero_iff]
  constructor
  · rintro ⟨i, hi, hu | ⟨_, hv⟩⟩
    · exact ⟨i, hi, Or.inl hu⟩
    · exact ⟨i, hi, Or.inr hv⟩
  · rintro ⟨i, hi, hu | hv⟩
    · exact ⟨i, hi, Or.inl hu⟩
    · exact ⟨i, hi, Or.inr ⟨hc, hv⟩⟩

end ClassicalFPP
