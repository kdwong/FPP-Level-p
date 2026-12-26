import ClassicalFPP.TensorEigenline

/-! Noncancellation along independent pairs of coordinate axes. -/

noncomputable section
open scoped TensorProduct
set_option autoImplicit false

namespace ClassicalFPP

variable {K A I V W : Type*} [CommRing K] [DecidableEq A] [DecidableEq I]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The signed sum along the two copies of an embedded set of axes. -/
def independentSignedTensorSum (e : I ↪ A) (S : Finset I) (u v : I → V) :
    (A ⊕ A → K) ⊗[K] V :=
  ∑ i ∈ S, ((Pi.single (.inl (e i)) 1 ⊗ₜ[K] u i) - (Pi.single (.inr (e i)) 1 ⊗ₜ[K] v i))

/-- Contraction with the positive coordinate of one prescribed axis. -/
def positiveTensorCoordinate (e : I ↪ A) (i : I) :
    (A ⊕ A → K) ⊗[K] V →ₗ[K] V :=
  (TensorProduct.lid K V).toLinearMap.comp
    (TensorProduct.map (LinearMap.proj (.inl (e i))) (LinearMap.id : V →ₗ[K] V))

theorem independentSignedTensorSum_coordinate (e : I ↪ A) (S : Finset I)
    (u v : I → V) (i : I) :
    positiveTensorCoordinate (K := K) e i (independentSignedTensorSum (K := K) e S u v) =
      if i ∈ S then u i else 0 := by
  classical
  simp [independentSignedTensorSum, positiveTensorCoordinate, LinearMap.comp_apply,
    TensorProduct.map_tmul, TensorProduct.lid_tmul, Pi.single_apply, e.injective.eq_iff, eq_comm]

theorem independentSignedTensorSum_ne_zero (e : I ↪ A) (S : Finset I)
    (u v : I → V) (i : I) (hi : i ∈ S) (hu : u i ≠ 0) :
    independentSignedTensorSum (K := K) e S u v ≠ 0 := by
  intro hz
  have he := independentSignedTensorSum_coordinate (K := K) e S u v i
  rw [hz, map_zero, if_pos hi] at he
  exact hu he.symm

/-- Applying a linear map to the second factor preserves the signed sum. -/
theorem independentSignedTensorSum_map (e : I ↪ A) (S : Finset I)
    (u v : I → V) (T : V →ₗ[K] W) :
    TensorProduct.map (LinearMap.id : (A ⊕ A → K) →ₗ[K] _) T
      (independentSignedTensorSum (K := K) e S u v) =
        independentSignedTensorSum (K := K) e S (fun i ↦ T (u i)) (fun i ↦ T (v i)) := by
  simp only [independentSignedTensorSum, map_sum, map_sub, TensorProduct.map_tmul, LinearMap.id_apply]

/-- A nonzero component after any fixed projection on the second factor
cannot be cancelled by contributions from the other axes. -/
theorem independentSignedTensorSum_projection_ne_zero (e : I ↪ A) (S : Finset I)
    (u v : I → V) (T : V →ₗ[K] W) (i : I) (hi : i ∈ S) (hu : T (u i) ≠ 0) :
    TensorProduct.map (LinearMap.id : (A ⊕ A → K) →ₗ[K] _) T
      (independentSignedTensorSum (K := K) e S u v) ≠ 0 := by
  rw [independentSignedTensorSum_map (K := K)]
  exact independentSignedTensorSum_ne_zero (K := K) e S _ _ i hi hu

end ClassicalFPP
