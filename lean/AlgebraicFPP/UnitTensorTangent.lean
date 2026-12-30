import SharedGK.RationalRepresentations.SeparatingPoints
import AlgebraicFPP.CoordinateDerivative

/-! Tangent directions of rank-one tensors of unit vectors. -/
noncomputable section
open TauCeti.Comodule
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace ClassicalFPP
open RationalComodule

variable {B K ι κ : Type} [CommRing B] [HopfAlgebra ℂ B] [Fintype ι] [Fintype κ]
  (p : K → B →ₐ[ℂ] ℂ) (hp : SeparatingPointFamily p)
  (b : ι × κ → B)
  (ht : ∀ k, ∃ (u : ι → ℂ) (v : κ → ℂ),
    (∑ i, u i * u i) = 1 ∧ (∑ j, v j * v j) = 1 ∧
    ∀ i j, p k (b (i,j)) = u i * v j)

include hp ht in
theorem unit_tensor_norm : ∑ ij, b ij * b ij = 1 := by
  apply hp
  intro k
  obtain ⟨u,v,hu,hv,h⟩ := ht k
  simp only [map_sum,map_mul,map_one,Fintype.sum_prod_type,h]
  calc
    _ = ∑ i, ∑ j, (u i * u i) * (v j * v j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 1 := by simp only [← Finset.mul_sum,hv,mul_one,hu]

include hp ht in
theorem unit_tensor_minor (i a : ι) (j d : κ) :
    b (i,j) * b (a,d) = b (i,d) * b (a,j) := by
  apply hp
  intro k
  obtain ⟨u,v,_,_,h⟩ := ht k
  simp only [map_mul,h]
  ring

include hp ht in
/-- At a basis tensor, the infinitesimal variation is supported in
the two incident axes and has zero coefficient on the tensor itself. -/
theorem unit_tensor_tangent (D : AlgebraicGroupLieAlgebra ℂ B) (a : ι) (d : κ)
    (h0 : ∀ ij, Coalgebra.counit (R := ℂ) (b ij) = if ij = (a,d) then 1 else 0)
    (i : ι) (j : κ) (he : i = a ↔ j = d) : tangentFunctional B D (b (i,j)) = 0 := by
  by_cases hi : i = a
  · have hj := he.mp hi
    subst i
    subst j
    have h := congrArg (tangentFunctional B D) (unit_tensor_norm p hp b ht)
    have h1 : tangentFunctional B D 1 = 0 := by
      change Coalgebra.counit (D.val (1 : B)) = (0 : ℂ)
      rw [D.val.map_one_eq_zero,map_zero]
    rw [map_sum,h1,Finset.sum_eq_single (a,d)] at h
    · rw [tangentFunctional_mul,h0,if_pos rfl,one_mul,mul_one] at h
      exact (mul_eq_zero.mp ((two_mul _).trans h)).resolve_left (by norm_num)
    · intro ij _ hne
      rw [tangentFunctional_mul,h0,if_neg hne,mul_zero,zero_mul,zero_add]
    · simp
  · have hj := mt he.mpr hi
    have h := congrArg (tangentFunctional B D) (unit_tensor_minor p hp b ht i a j d)
    simpa [tangentFunctional_mul,h0,hi,hj] using h

end ClassicalFPP
