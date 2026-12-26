import ClassicalFPP.RationalConnectedSesquilinearForm

/-! Differentiation of the algebraic conjugate-pair identity. -/

noncomputable section
open WithConv TauCeti.Comodule
open scoped TensorProduct ComplexConjugate
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 150000

namespace ClassicalFPP.RationalComodule

variable {B V : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup V] [Module ℂ V]

/-- The full algebraic conjugate-pair identity implies the corresponding
infinitesimal identity, without a connectedness assumption. -/
theorem sesquilinear_differential_of_invariant
    (γ : CoordinateConjugation B) (hB : AlgebraicPointsSeparate B)
    (c : TauCeti.Comodule ℂ B V) (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hb : ∀ (p : WithConv (B →ₐ[ℂ] ℂ)) (v w : V),
      b (atPoint (γ.point p).ofConv c v) (atPoint p.ofConv c w) = b v w)
    (D : AlgebraicGroupLieAlgebra ℂ B) (v w : V) :
    b (LinearMap.tensorComponent (tangentFunctional B (γ.tangent D)) (c.coact v)) w +
      b v (LinearMap.tensorComponent (tangentFunctional B D) (c.coact w)) = 0 := by
  let e := ConjugateSpace.of V
  let C := conjugateCoaction γ c hB
  letI := c
  letI := C
  letI := tensor ℂ B (ConjugateSpace V) V
  let c₁ : TauCeti.Comodule ℂ B ℂ := TauCeti.Comodule.trivial
  letI := c₁
  let F : (ConjugateSpace V ⊗[ℂ] V) →ₗ[ℂ] ℂ :=
    TensorProduct.lift (b.comp e.symm.toLinearMap)
  have hF (x y : V) : F (e x ⊗ₜ[ℂ] y) = b x y := by
    change b (e.symm (e x)) y = b x y
    rw [LinearEquiv.symm_apply_apply]
  have htr (p : B →ₐ[ℂ] ℂ) (z : ℂ) : atPoint p c₁ z = z := by
    change LinearMap.tensorComponent p.toLinearMap (z ⊗ₜ[ℂ] (1 : B)) = z
    simp
  let f : Hom ℂ B (ConjugateSpace V ⊗[ℂ] V) ℂ := by
    refine ⟨F, ?_⟩
    apply colinear_of_algebraicPoints hB
    intro p z
    rw [htr]
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a d ha hd => simp only [map_add, ha, hd]
    | tmul x y =>
      obtain ⟨u, rfl⟩ := e.surjective x
      rw [atPoint_tensor p C c, conjugateCoaction_atPoint, hF, hF]
      exact hb (toConv p) u y
  have ht : tangentFunctional B D 1 = 0 := by
    change Coalgebra.counit (D.val 1) = 0
    simp
  have hz (z : ℂ) : coactComponent (tangentFunctional B D) z = 0 := by
    change LinearMap.tensorComponent (tangentFunctional B D) (z ⊗ₜ[ℂ] (1 : B)) = 0
    rw [LinearMap.tensorComponent_tmul, ht, zero_smul]
  have h := differential_natural D f (e v ⊗ₜ[ℂ] w)
  change coactComponent (tangentFunctional B D) (F (e v ⊗ₜ[ℂ] w)) =
    F (coactComponent (tangentFunctional B D) (e v ⊗ₜ[ℂ] w)) at h
  rw [hz, differential_tensor, map_add] at h
  change 0 =
    F (LinearMap.tensorComponent (tangentFunctional B D)
      (conjugateCoactionMap γ c (e v)) ⊗ₜ[ℂ] w) +
    F (e v ⊗ₜ[ℂ] LinearMap.tensorComponent (tangentFunctional B D) (c.coact w)) at h
  rw [conjugateCoactionMap_component, γ.functional_tangent, hF, hF] at h
  exact h.symm

end ClassicalFPP.RationalComodule
