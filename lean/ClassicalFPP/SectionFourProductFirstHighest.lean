import ClassicalFPP.SectionFourOriginalProductHighestFactors

/-! The first factor highest vector in an ordered original compact product. -/

noncomputable section
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing

private theorem firstFactor_tangent_zero {B V : Type*} [CommRing B] [HopfAlgebra ℂ B]
    [AddCommGroup V] [Module ℂ V] (d : TauCeti.Comodule ℂ B V) :
    (letI := d; coactComponent (tangentFunctional B (0 : AlgebraicGroupLieAlgebra ℂ B))) =
      (0 : Module.End ℂ V) := by
  letI := d
  exact (RationalComodule.lieAction (B := B) V).map_zero

variable {n p q : ℕ} (c : Fin n → ℝ) (e : Fin n ≃ Fin p ⊕ Fin q)
local notation "c₁" => c ∘ e.symm ∘ Sum.inl
local notation "c₂" => c ∘ e.symm ∘ Sum.inr
local notation "A₀" => compactLeviCoordinateAlgebra n c
local notation "A₁" => compactLeviCoordinateAlgebra p (c₁)
local notation "A₂" => compactLeviCoordinateAlgebra q (c₂)
variable (φ : (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c) ≃ₐc[ℂ]
  (ℂ ⊗[ℝ] (compactLeviCoordinateAlgebra p (c ∘ e.symm ∘ Sum.inl) ⊗[ℝ]
    compactLeviCoordinateAlgebra q (c ∘ e.symm ∘ Sum.inr))))
  (hφ : originalCompactProductMatrixComparison n c e φ)
  (hsep : ∀ i j, c (e.symm (.inl i)) ≠ c (e.symm (.inr j)))

include φ hφ hsep

/-- The first tangent acts on its own original axes and vanishes on
the entire complementary block. -/
theorem originalCompactProductTangentLift_first_matrix
    (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₁)) :
    (originalLeviNativeTangentMatrix n c (originalCompactProductTangentLift c e φ D 0)).submatrix
      e.symm e.symm = Matrix.fromBlocks (originalLeviNativeTangentMatrix p (c₁) D) 0 0 0 := by
  let Y := originalCompactProductTangentLift c e φ D 0
  have hl := originalCompactProductLeftCoordinate_nativeTangent n c e φ hφ Y
  have hr := originalCompactProductRightCoordinate_nativeTangent n c e φ hφ Y
  rw [originalCompactProductTangentLift_left c e φ D 0] at hl
  rw [originalCompactProductTangentLift_right c e φ D 0,
    originalLeviNativeTangentMatrix_zero (c₂)] at hr
  ext (i | i) (j | j)
  · exact (congrArg (fun M ↦ M i j) hl).symm
  · exact originalLeviNativeTangentMatrix_entry_eq_zero c Y _ _ (hsep i j)
  · exact originalLeviNativeTangentMatrix_entry_eq_zero c Y _ _ (hsep j i).symm
  · exact (congrArg (fun M ↦ M i j) hr).symm

theorem originalCompactProductTangentLift_first_diagonal
    (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₁)) (β : Fin p → ℂ)
    (hD : originalLeviNativeTangentMatrix p (c₁) D = Matrix.diagonal β) :
    originalLeviNativeTangentMatrix n c (originalCompactProductTangentLift c e φ D 0) =
      Matrix.diagonal (Sum.elim β (fun _ : Fin q ↦ (0 : ℂ)) ∘ e) := by
  have hm := originalCompactProductTangentLift_first_matrix c e φ hφ hsep D
  rw [hD] at hm
  ext i j
  obtain ⟨i, rfl⟩ := e.symm.surjective i
  obtain ⟨j, rfl⟩ := e.symm.surjective j
  have h := congrArg (fun M ↦ M i j) hm
  cases i <;> cases j <;>
    simpa only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.diagonal_apply, Function.comp_apply, e.apply_symm_apply,
      e.symm.injective.eq_iff, Sum.inl.injEq, Sum.inr.injEq, Sum.elim_inl, Sum.elim_inr,
      Sum.inl_ne_inr, Sum.inr_ne_inl, if_false, ite_self] using h

theorem originalCompactProductTangentLift_first_upper
    (hfirst : StrictMono (fun i : Fin p ↦ e.symm (.inl i)))
    (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₁))
    (hD : ∀ i j : Fin p, j ≤ i → originalLeviNativeTangentMatrix p (c₁) D i j = 0) :
    ∀ i j : Fin n, j ≤ i →
      originalLeviNativeTangentMatrix n c (originalCompactProductTangentLift c e φ D 0) i j = 0 := by
  have hm := originalCompactProductTangentLift_first_matrix c e φ hφ hsep D
  intro i j hji
  obtain ⟨i, rfl⟩ := e.symm.surjective i
  obtain ⟨j, rfl⟩ := e.symm.surjective j
  have h := congrArg (fun M ↦ M i j) hm
  cases i with
  | inl i =>
    cases j with
    | inl j => exact h.trans (hD i j (hfirst.le_iff_le.mp hji))
    | inr j => exact h
  | inr i => cases j <;> exact h

/-- A full highest vector determines the prescribed highest vector of
the first compact factor, without requiring that the full vector be pure. -/
theorem originalCompactProduct_first_highest
    (hfirst : StrictMono (fun i : Fin p ↦ e.symm (.inl i)))
    (τ : CompactType A₁) (σ : CompactType A₂) (θ : CompactType A₀)
    (α : Fin n → ℂ)
    (F : ((Fin τ.dim → ℂ) ⊗[ℂ] (Fin σ.dim → ℂ)) →ₗ[ℂ] (Fin θ.dim → ℂ))
    (hF : Function.Bijective F)
    (hco : (TensorProduct.map F LinearMap.id).comp
      (transportedProductRationalTensor τ.action σ.action φ.symm.toBialgHom).coact = θ.action.coact.comp F)
    (v : Fin θ.dim → ℂ) (hv : OriginalNativeMatrixHighestVector c θ.action α v) :
    ∃ u : Fin τ.dim → ℂ,
      OriginalNativeMatrixHighestVector (c₁) τ.action (α ∘ e.symm ∘ Sum.inl) u := by
  let t := (LinearEquiv.ofBijective F hF).symm v
  have hFt : F t = v := (LinearEquiv.ofBijective F hF).apply_symm_apply v
  have ht : t ≠ 0 := fun hz ↦ hv.1 (hFt.symm.trans (hz ▸ F.map_zero))
  have hOp (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₁))
      (z : (Fin τ.dim → ℂ) ⊗[ℂ] (Fin σ.dim → ℂ)) :
      (letI := θ.action; coactComponent (tangentFunctional (ℂ ⊗[ℝ] A₀)
        (originalCompactProductTangentLift c e φ D 0)) (F z)) =
      F (TensorProduct.map (letI := τ.action; coactComponent (tangentFunctional _ D)) LinearMap.id z) := by
    rw [rationalLinearMap_tangent (transportedProductRationalTensor τ.action σ.action φ.symm.toBialgHom)
      θ.action F hco]
    apply congrArg F
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      rw [transportedProductRationalTensor_tangent]
      change ((letI := τ.action; coactComponent (tangentFunctional _
          (coordinateTangentMap (originalCompactProductLeftCoordinate n c e φ)
            (originalCompactProductTangentLift c e φ D 0))) x) ⊗ₜ[ℂ] y) +
        (x ⊗ₜ[ℂ] (letI := σ.action; coactComponent (tangentFunctional _
          (coordinateTangentMap (originalCompactProductRightCoordinate n c e φ)
            (originalCompactProductTangentLift c e φ D 0))) y)) = _
      rw [originalCompactProductTangentLift_left c e φ D 0,
        originalCompactProductTangentLift_right c e φ D 0]
      simp only [firstFactor_tangent_zero σ.action, LinearMap.zero_apply, TensorProduct.tmul_zero, add_zero,
        TensorProduct.map_tmul, LinearMap.id_apply]
  apply exists_spectator_native_highest_of_tensor_equations (c₁) τ.action
    (α ∘ e.symm ∘ Sum.inl) ((TensorProduct.comm ℂ _ _) t) (by simpa using ht)
  · intro D β hD
    rw [TensorProduct.map_comm]
    have heq : TensorProduct.map (letI := τ.action; coactComponent (tangentFunctional _ D))
        LinearMap.id t = (∑ i, (α ∘ e.symm ∘ Sum.inl) i * β i) • t := by
      let γ : Fin n → ℂ := Sum.elim β (fun _ : Fin q ↦ (0 : ℂ)) ∘ e
      have hsum : (∑ i : Fin n, α i * γ i) = ∑ i : Fin p, (α ∘ e.symm ∘ Sum.inl) i * β i := by
        rw [← e.symm.sum_comp (fun i ↦ α i * γ i)]
        simp only [γ, Function.comp_apply, e.apply_symm_apply, Fintype.sum_sum_type,
          Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
      apply hF.1
      rw [F.map_smul, ← hOp D t, hFt]
      exact (hv.2.1 _ γ (originalCompactProductTangentLift_first_diagonal c e φ hφ hsep D β hD)).trans
        (congrArg (fun z : ℂ ↦ z • v) hsum)
    rw [heq, map_smul]
  · intro D hD
    rw [TensorProduct.map_comm]
    have heq : TensorProduct.map (letI := τ.action; coactComponent (tangentFunctional _ D))
        LinearMap.id t = 0 := by
      apply hF.1
      rw [F.map_zero, ← hOp D t, hFt]
      exact hv.2.2 _ (originalCompactProductTangentLift_first_upper c e φ hφ hsep hfirst D hD)
    rw [heq, map_zero]

end ClassicalFPP.SectionFour
