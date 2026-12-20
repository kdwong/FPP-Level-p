import ClassicalFPP.SectionFourOriginalProductHighestAssembly
import ClassicalFPP.ProductTensorEigenvectors

/-! The complementary native highest vector of a separately highest tensor. -/

noncomputable section
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

set_option maxHeartbeats 600000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {m : ℕ} (c : Fin m → ℝ)
  {U W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
  (d : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra m c) W)
  (η : Fin m → ℂ)

/-- Separate native Cartan and positive equations on the complementary
factor of a nonzero tensor give a nonzero native highest vector in that
factor. The tensor need not be pure and neither space need be finite. -/
theorem exists_spectator_native_highest_of_tensor_equations
    (t : U ⊗[ℂ] W) (ht : t ≠ 0)
    (hdiag : ∀ (Y : AlgebraicGroupLieAlgebra ℂ
        (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra m c)) (β : Fin m → ℂ),
      originalLeviNativeTangentMatrix m c Y = Matrix.diagonal β →
      TensorProduct.map (LinearMap.id : U →ₗ[ℂ] U)
        (letI := d; coactComponent (tangentFunctional _ Y)) t = (∑ i, η i * β i) • t)
    (hupper : ∀ Y : AlgebraicGroupLieAlgebra ℂ
        (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra m c),
      (∀ i j : Fin m, j ≤ i → originalLeviNativeTangentMatrix m c Y i j = 0) →
      TensorProduct.map (LinearMap.id : U →ₗ[ℂ] U)
        (letI := d; coactComponent (tangentFunctional _ Y)) t = 0) :
    ∃ w : W, OriginalNativeMatrixHighestVector c d η w := by
  letI := d
  letI : Nontrivial U := by
    by_contra hn
    letI : Subsingleton U := not_nontrivial_iff_subsingleton.mp hn
    exact ht (Subsingleton.elim _ _)
  letI : Nontrivial W := by
    by_contra hn
    letI : Subsingleton W := not_nontrivial_iff_subsingleton.mp hn
    exact ht (Subsingleton.elim _ _)
  let T := AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra m c)
  let Diag := {z : T × (Fin m → ℂ) // originalLeviNativeTangentMatrix m c z.1 = Matrix.diagonal z.2}
  let Upper := {Y : T // ∀ i j : Fin m, j ≤ i → originalLeviNativeTangentMatrix m c Y i j = 0}
  let op : Diag ⊕ Upper → Module.End ℂ W :=
    Sum.elim (fun z ↦ coactComponent (tangentFunctional _ z.val.1))
      (fun z ↦ coactComponent (tangentFunctional _ z.val))
  let a : Diag ⊕ Upper → ℂ :=
    Sum.elim (fun z ↦ ∑ i, η i * z.val.2 i) (fun _ ↦ 0)
  have he := exists_externalTensor_commonEigenvector_iff
    (fun e : Empty ↦ (e.elim : Module.End ℂ U)) op (fun e : Empty ↦ (e.elim : ℂ)) a
  have hright : ∀ z, TensorProduct.map (LinearMap.id : U →ₗ[ℂ] U) (op z) t = a z • t := by
    intro z
    cases z with
    | inl z => exact hdiag z.val.1 z.val.2 z.property
    | inr z => simpa only [op, a, Sum.elim_inr, zero_smul] using hupper z.val z.property
  obtain ⟨_, w, hw, heq⟩ := he.mp ⟨t, ht, (fun e ↦ e.elim), hright⟩
  refine ⟨w, hw, ?_, ?_⟩
  · intro Y β hY
    exact heq (.inl ⟨(Y, β), hY⟩)
  · intro Y hY
    have h := heq (.inr ⟨Y, hY⟩)
    change coactComponent (tangentFunctional _ Y) w = (0 : ℂ) • w at h
    simpa only [zero_smul] using h

end ClassicalFPP.SectionFour
