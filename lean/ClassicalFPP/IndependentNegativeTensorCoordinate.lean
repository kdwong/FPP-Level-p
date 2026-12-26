import ClassicalFPP.IndependentSignedTensorSum

/-! Noncancellation in the negative defining axes of the same signed sum. -/

noncomputable section
open scoped TensorProduct
set_option autoImplicit false

namespace ClassicalFPP

variable {K A I V W : Type*} [CommRing K] [DecidableEq A] [DecidableEq I]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

def negativeTensorCoordinate (e : I ↪ A) (i : I) :
    (A ⊕ A → K) ⊗[K] V →ₗ[K] V :=
  (TensorProduct.lid K V).toLinearMap.comp
    (TensorProduct.map (LinearMap.proj (.inr (e i))) (LinearMap.id : V →ₗ[K] V))

theorem independentSignedTensorSum_negative_coordinate (e : I ↪ A) (S : Finset I)
    (u v : I → V) (i : I) :
    negativeTensorCoordinate (K := K) e i (independentSignedTensorSum (K := K) e S u v) =
      if i ∈ S then -v i else 0 := by
  classical
  simp [independentSignedTensorSum, negativeTensorCoordinate, LinearMap.comp_apply,
    TensorProduct.map_tmul, TensorProduct.lid_tmul, Pi.single_apply, e.injective.eq_iff, eq_comm]
  split_ifs <;> simp

/-- A nonzero projected negative-axis coefficient prevents cancellation
in the original signed moving sum. -/
theorem independentSignedTensorSum_projection_ne_zero_of_negative
    (e : I ↪ A) (S : Finset I) (u v : I → V) (T : V →ₗ[K] W)
    (i : I) (hi : i ∈ S) (hv : T (v i) ≠ 0) :
    TensorProduct.map (LinearMap.id : (A ⊕ A → K) →ₗ[K] _) T
      (independentSignedTensorSum (K := K) e S u v) ≠ 0 := by
  rw [independentSignedTensorSum_map (K := K)]
  intro hz
  have he := independentSignedTensorSum_negative_coordinate (K := K) e S
    (fun j ↦ T (u j)) (fun j ↦ T (v j)) i
  rw [hz, map_zero, if_pos hi] at he
  exact hv (neg_eq_zero.mp he.symm)

end ClassicalFPP
