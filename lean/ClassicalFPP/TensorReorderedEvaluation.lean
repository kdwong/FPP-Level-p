import ClassicalFPP.TensorCoefficientEvaluation

/-! The original tensor evaluation in the order used for the two compact factors. -/

noncomputable section
open scoped TensorProduct InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {P U Q Z : Type*}
  [NormedAddCommGroup P] [InnerProductSpace ℂ P] [FiniteDimensional ℂ P]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [FiniteDimensional ℂ Q]
  [AddCommGroup Z] [Module ℂ Z]

/-- The prescribed interchange of the middle and last factors is isometric. -/
def tensorMiddleSwap : P ⊗[ℂ] (U ⊗[ℂ] Q) ≃ₗᵢ[ℂ] (P ⊗[ℂ] Q) ⊗[ℂ] U :=
  (TensorProduct.congrIsometry (LinearIsometryEquiv.refl ℂ P)
    (TensorProduct.commIsometry ℂ U Q)).trans (TensorProduct.assocIsometry ℂ P Q U).symm

/-- Inserting the highest vector uses exactly the inverse of this interchange. -/
theorem tensorMiddleSwap_insert (v : U) (z : P ⊗[ℂ] Q) :
    tensorMiddleSwap (TensorProduct.map (LinearMap.id : P →ₗ[ℂ] P)
      ((TensorProduct.mk ℂ U Q) v) z) = z ⊗ₜ[ℂ] v := by
  induction z using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, TensorProduct.zero_tmul]
    exact (tensorMiddleSwap (P := P) (U := U) (Q := Q)).map_zero
  | add a b ha hb => simp only [map_add, ha, hb, TensorProduct.add_tmul]
  | tmul a b => rfl

/-- The inducing quotient and the split functional, in the two-factor compact order. -/
def tensorReorderedEvaluation (z : P ⊗[ℂ] Q) (f : U →ₗ[ℂ] Z) :
    P ⊗[ℂ] (U ⊗[ℂ] Q) →ₗ[ℂ] Z :=
  (tensorFunctionalEvaluation z f).comp tensorMiddleSwap.toLinearMap

theorem tensorReorderedEvaluation_tmul (z : P ⊗[ℂ] Q) (f : U →ₗ[ℂ] Z)
    (x : P) (u : U) (y : Q) :
    tensorReorderedEvaluation z f (x ⊗ₜ[ℂ] (u ⊗ₜ[ℂ] y)) =
      ⟪z, x ⊗ₜ[ℂ] y⟫_ℂ • f u := rfl

private theorem tensorMiddleSwap_inner_insert (z : P ⊗[ℂ] Q) (v : U)
    (w : P ⊗[ℂ] (U ⊗[ℂ] Q)) :
    ⟪z ⊗ₜ[ℂ] v, tensorMiddleSwap w⟫_ℂ =
      ⟪TensorProduct.map (LinearMap.id : P →ₗ[ℂ] P) ((TensorProduct.mk ℂ U Q) v) z, w⟫_ℂ := by
  let e := tensorMiddleSwap (P := P) (U := U) (Q := Q)
  change ⟪z ⊗ₜ[ℂ] v, e w⟫_ℂ = _
  induction w using TensorProduct.induction_on with
  | zero =>
    rw [e.map_zero]
    simp only [TensorProduct.inner_def, map_zero]
  | add a b ha hb =>
    rw [e.map_add a b]
    simp only [TensorProduct.inner_def, map_add] at ha hb ⊢
    rw [ha, hb]
  | tmul x u =>
    induction u using TensorProduct.induction_on with
    | zero =>
      simp only [TensorProduct.tmul_zero]
      rw [e.map_zero]
      simp only [TensorProduct.inner_def, map_zero]
    | add a b ha hb =>
      simp only [TensorProduct.tmul_add]
      rw [e.map_add]
      simp only [TensorProduct.inner_def, map_add] at ha hb ⊢
      rw [ha, hb]
    | tmul u y =>
      change ⟪z ⊗ₜ[ℂ] v, (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] u⟫_ℂ = _
      rw [TensorProduct.inner_tmul]
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero, TensorProduct.inner_def, LinearMap.map_zero₂,
          LinearMap.zero_apply, zero_mul]
      | add a b ha hb =>
        simp only [map_add, TensorProduct.inner_def, LinearMap.map_add₂,
          LinearMap.add_apply, add_mul] at ha hb ⊢
        rw [ha, hb]
      | tmul a b =>
        change (⟪a, x⟫_ℂ * ⟪b, y⟫_ℂ) * ⟪v, u⟫_ℂ =
          ⟪a, x⟫_ℂ * (⟪v, u⟫_ℂ * ⟪b, y⟫_ℂ)
        ring

/-- The previously proved quotient coefficient computes the coefficient of
this same inserted tensor, with all three prescribed factors retained. -/
theorem tensorReorderedEvaluation_coefficient (z : P ⊗[ℂ] Q) (v : U)
    (f : U →ₗ[ℂ] Z) (l : Z →ₗ[ℂ] ℂ)
    (hl : ∀ u, l (f u) = ⟪v, u⟫_ℂ) (w : P ⊗[ℂ] (U ⊗[ℂ] Q)) :
    l (tensorReorderedEvaluation z f w) =
      ⟪TensorProduct.map (LinearMap.id : P →ₗ[ℂ] P) ((TensorProduct.mk ℂ U Q) v) z, w⟫_ℂ := by
  exact (tensorFunctionalEvaluation_coefficient z v f l hl (tensorMiddleSwap w)).trans
    (tensorMiddleSwap_inner_insert z v w)

end ClassicalFPP
