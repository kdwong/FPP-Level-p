import ClassicalFPP.SectionFourOriginalProductHighestAssembly

/-! Highest tensors for two increasingly ordered sets of original axes. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
variable (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
  (C : BottomLayerCartan (originalNativeCompactWeightData n) (originalContentParabolic n μ hμ hc))
local notation "c" => signedContent μ
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c

/-- The tensor of the two prescribed native highest vectors is highest
for the original compact Levi, with its exact joined weight. -/
theorem originalContentCartan_ordered_product_highest
    {p q : ℕ} (e : Fin n ≃ Fin p ⊕ Fin q)
    (φ : B ≃ₐc[ℂ] (ℂ ⊗[ℝ] (compactLeviCoordinateAlgebra p (c ∘ e.symm ∘ Sum.inl) ⊗[ℝ]
      compactLeviCoordinateAlgebra q (c ∘ e.symm ∘ Sum.inr))))
    (hφ : originalCompactProductMatrixComparison n c e φ)
    (hl : Monotone (fun i : Fin p ↦ e.symm (.inl i)))
    (hr : Monotone (fun j : Fin q ↦ e.symm (.inr j)))
    (τ : CompactType (compactLeviCoordinateAlgebra p (c ∘ e.symm ∘ Sum.inl)))
    (σ : CompactType (compactLeviCoordinateAlgebra q (c ∘ e.symm ∘ Sum.inr)))
    (θ : LeviCompactType B) (ξ : C.Weight) (α : Fin p → ℂ) (β : Fin q → ℂ)
    (hα : ∀ i, originalNativeCompactWeightCoordinates n ξ (e.symm (.inl i)) = α i)
    (hβ : ∀ j, originalNativeCompactWeightCoordinates n ξ (e.symm (.inr j)) = β j)
    (v : Fin τ.dim → ℂ) (w : Fin σ.dim → ℂ)
    (hv : OriginalNativeMatrixHighestVector (c ∘ e.symm ∘ Sum.inl) τ.action α v)
    (hw : OriginalNativeMatrixHighestVector (c ∘ e.symm ∘ Sum.inr) σ.action β w)
    (F : ((Fin τ.dim → ℂ) ⊗[ℂ] (Fin σ.dim → ℂ)) →ₗ[ℂ] (Fin θ.dim → ℂ))
    (hF : Function.Injective F)
    (hco : (TensorProduct.map F LinearMap.id).comp
      (transportedProductRationalTensor τ.action σ.action φ.symm.toBialgHom).coact = θ.action.coact.comp F) :
    C.IsLeviHighestWeight θ ξ := by
  apply originalContentCartan_product_highest n μ hμ hc C (p := p) (q := 0) (r := q)
    e φ.symm.toBialgHom ?_ ?_ hr ?_ ?_ τ σ θ ξ α β hα hβ v w ?_ hw F hF hco
  · intro i j hij
    change e.symm (.inl i) ≤ e.symm (.inl j)
    exact hl hij
  · intro i
    exact Fin.elim0 i
  · intro Y
    exact originalCompactProductLeftCoordinate_nativeTangent n c e φ hφ Y
  · intro Y
    exact originalCompactProductRightCoordinate_nativeTangent n c e φ hφ Y
  · refine ⟨hv.1, hv.2.1, ?_⟩
    intro Y htop _
    apply hv.2.2 Y
    intro i j hij
    have hz := htop i j hij
    change originalLeviNativeTangentMatrix p (c ∘ e.symm ∘ Sum.inl) Y i j = 0 at hz
    exact hz

end ClassicalFPP.SectionFour
