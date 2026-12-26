import ClassicalFPP.SectionFiveQuaternionicProductDetectingType
import ClassicalFPP.SectionFiveQuaternionicBlockDefiningType

/-! Highest weights of the constructed product detecting types in every positive first rank. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionSix TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace ClassicalFPP.SectionFive

private local instance (a b : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin a) (Fin b))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (a b : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin a) (Fin b))) :=
  isKilling_complexification

/-- A nonzero moving coefficient on a prescribed negative compact factor
constructs the original product compact type with first positive row equal
to one box. The detecting map and its exact highest weight are retained. -/
theorem originalQuaternionic_exists_highest_product_detection
    (a n : ℕ) (ha : 0 < a)
    (ρ : CompactType (quaternionicCompactCoordinateAlgebra (n + 1)))
    (χ : Module.Dual ℂ (minusculeCartan (I := Fin (n + 1))))
    (hρ : OriginalCompactTypeHighest n ρ χ)
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (c : RationalRepresentation (quaternionicCompactCoordinateAlgebra (n + 1)) V) :
    letI := ρ.action
    letI := c
    ∀ (F : Hom ℂ (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra (n + 1)) (Fin ρ.dim → ℂ) V)
    (φ : (Fin a ⊕ Fin a → ℂ) ⊗[ℂ] V →ₗ[ℂ] W)
    (hne : φ.comp (TensorProduct.map
      (LinearMap.id : (Fin a ⊕ Fin a → ℂ) →ₗ[ℂ] _) F.toLinearMap) ≠ 0),
    ∃ θ : CompactType (quaternionicCompactProductCoordinateAlgebra a (n + 1)),
      (originalQuaternionicCompactWeightData a (n + 1)).IsHighestWeight θ
        (originalQuaternionicCompactWeightEquiv a (n + 1)
          (minusculeSignedWeight (.inl (⟨0, ha⟩ : Fin a)), χ)) ∧
      (letI := θ.action
       letI := productRationalTensor (quaternionicCompactBlockDefining a) c
       ∃ G : Hom ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra a (n + 1))
         (Fin θ.dim → ℂ) ((Fin a ⊕ Fin a → ℂ) ⊗[ℂ] V), φ.comp G.toLinearMap ≠ 0) := by
  letI := ρ.action
  letI := c
  intro F φ hne
  cases a with
  | zero => omega
  | succ p =>
    let hfactor := quaternionicCompactBlockDefining_exists_compactType p
    let τ := hfactor.choose
    have hτ := hfactor.choose_spec.1
    letI := τ.action
    let F₁ := hfactor.choose_spec.2.choose
    have hF₁ := hfactor.choose_spec.2.choose_spec
    let hproduct := originalQuaternionic_exists_product_detecting_type
      (p + 1) (n + 1) τ ρ (quaternionicCompactBlockDefining (p + 1)) c F₁ hF₁ F φ hne
    let θ := hproduct.choose
    have hprod := hproduct.choose_spec.1
    letI := θ.action
    letI := productRationalTensor (quaternionicCompactBlockDefining (p + 1)) c
    let G := hproduct.choose_spec.2.choose
    have hn := hproduct.choose_spec.2.choose_spec
    exact ⟨θ, originalQuaternionic_productType_highestWeight p n τ ρ θ hprod
      _ χ hτ hρ, G, hn⟩

end ClassicalFPP.SectionFive
