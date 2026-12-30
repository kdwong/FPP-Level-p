import AlgebraicFPP.UnitTensorTangent

/-! Infinitesimal motion of a unit tensor under a rational group action. -/
noncomputable section
open TauCeti.Comodule Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace ClassicalFPP.RationalComodule

theorem differential_unit_tensor
    {B K ι κ V : Type} [CommRing B] [HopfAlgebra ℂ B] [Fintype ι] [Fintype κ]
    [AddCommGroup V] [Module ℂ V] (c : TauCeti.Comodule ℂ B V)
    (p : K → B →ₐ[ℂ] ℂ) (hp : SeparatingPointFamily p)
    (ℓ : ι × κ → Dual ℂ V) (X : V) (a : ι) (d : κ)
    (h0 : ∀ ij, ℓ ij X = if ij = (a,d) then 1 else 0)
    (ht : ∀ k, ∃ (u : ι → ℂ) (v : κ → ℂ),
      (∑ i, u i * u i) = 1 ∧ (∑ j, v j * v j) = 1 ∧
      ∀ i j, ℓ (i,j) (atPoint (p k) c X) = u i * v j)
    (D : AlgebraicGroupLieAlgebra ℂ B) (i : ι) (j : κ) (he : i = a ↔ j = d) :
    ℓ (i,j) (LinearMap.tensorComponent (tangentFunctional B D) (c.coact X)) = 0 := by
  letI := c
  let b (ij : ι × κ) := matrixCoefficient (C := B) (ℓ ij) X
  refine (coefficient_component c (tangentFunctional B D) (ℓ (i,j)) X).symm.trans ?_
  refine unit_tensor_tangent p hp b ?_ D a d ?_ i j he
  · intro k
    obtain ⟨u,v,hu,hv,h⟩ := ht k
    exact ⟨u,v,hu,hv,fun m n ↦
      (coefficient_component c (p k).toLinearMap (ℓ (m,n)) X).trans (h m n)⟩
  · intro ij
    refine (coefficient_component c (Coalgebra.counit (R := ℂ)) (ℓ ij) X).trans ?_
    exact (congrArg (ℓ ij) (counit_component (B := B) X)).trans (h0 ij)

end ClassicalFPP.RationalComodule
