import ClassicalFPP.OriginalProductHermitian
import ClassicalFPP.ProductHarishChandraSignature

noncomputable section

open WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

universe u

variable {A₁ A₂ g h G H W : Type u}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [LieAlgebra.IsSemisimple ℝ h]
  [Group G] [Group H]
  [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [CompactSpace H]
  [MeasurableSpace H] [BorelSpace H] [BorelSpace (G × H)]
  [AddCommGroup W] [Module ℂ W]
  (P : CartanPair A₁ g) (Q : CartanPair A₂ h)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The original binary product has irreducible Hermitian factors for which
indefiniteness on either factor's first level implies indefiniteness on the
product first level. The tensor and form decompositions are conclusions
of the preceding theorem, rather than hypotheses here. -/
theorem originalProduct_firstLevel_signature_reduction
    (X : HarishChandraAction (productCartanPair P Q) W) (hX : X.IsIrreducible)
    (HX : X.InvariantHermitianForm) (hHX : HX.toForm ≠ 0)
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (h₁ : SeparatingPointFamily fun k => (ε₁ k).ofConv)
    (h₂ : SeparatingPointFamily fun l => (ε₂ l).ofConv)
    (hc₁ : ∀ z, Continuous fun k => (ε₁ k).ofConv z)
    (hc₂ : ∀ z, Continuous fun l => (ε₂ l).ofConv z)
    (κ₁ : G → A₁ →ₐ[ℝ] ℝ) (κ₂ : H → A₂ →ₐ[ℝ] ℝ)
    (hκ₁ : ∀ k, (ε₁ k).ofConv = complexPoint A₁ (κ₁ k))
    (hκ₂ : ∀ l, (ε₂ l).ofConv = complexPoint A₂ (κ₂ l)) :
    ∃ (U V : ModuleCat.{u} ℂ) (Y₁ : HarishChandraAction P U) (Y₂ : HarishChandraAction Q V)
        (H₁ : Y₁.InvariantHermitianForm) (H₂ : Y₂.InvariantHermitianForm),
      Y₁.IsIrreducible ∧ Y₂.IsIrreducible ∧ H₁.toForm ≠ 0 ∧ H₂.toForm ≠ 0 ∧
      ∀ (D₁ : CompactWeightData P) (D₂ : CompactWeightData Q)
        {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (τ : CompactType (A₁ ⊗[ℝ] A₂)),
        (productCompactWeightData D₁ D₂ ha hb).IsLowest X.compactAction τ →
        ∃ (τ₁ : CompactType A₁) (τ₂ : CompactType A₂),
          D₁.IsLowest Y₁.compactAction τ₁ ∧ D₂.IsLowest Y₂.compactAction τ₂ ∧
          ((IndefiniteOn H₁.toForm (Y₁.firstNoncompactLevel D₁) ∨
            IndefiniteOn H₂.toForm (Y₂.firstNoncompactLevel D₂)) →
            IndefiniteOn HX.toForm (X.firstNoncompactLevel (productCompactWeightData D₁ D₂ ha hb))) := by
  obtain ⟨U, V, Y₁, Y₂, H₁, H₂, hI₁, hI₂, hH₁, hH₂, F, hF, _, hform⟩ :=
    originalProduct_hermitian_tensor_decomposition P Q X hX HX hHX
      ε₁ ε₂ h₁ h₂ hc₁ hc₂ κ₁ hκ₁
  refine ⟨U, V, Y₁, Y₂, H₁, H₂, hI₁, hI₂, hH₁, hH₂, ?_⟩
  intro D₁ D₂ a b ha hb τ hτ
  obtain ⟨τ₁, τ₂, Fτ, hFτ⟩ :=
    productCompactType_rational_tensor_isomorphism ε₁ ε₂ h₁ h₂ τ
  have hτ' := (isLowest_iff_of_bijectiveRationalHom (productCompactWeightData D₁ D₂ ha hb)
    (productRationalTensor Y₁.compactAction Y₂.compactAction) X.compactAction F hF τ).mpr hτ
  obtain ⟨hτ₁, hτ₂⟩ := (isLowest_productRationalTensor_iff ε₁ ε₂ h₁ h₂
    D₁ D₂ ha hb Y₁.compactAction Y₂.compactAction τ₁ τ₂ τ Fτ hFτ).mp hτ'
  refine ⟨τ₁, τ₂, hτ₁, hτ₂, fun hi => ?_⟩
  exact indefinite_firstNoncompactLevel_product ε₁ ε₂ h₁ h₂ κ₁ κ₂ hκ₁ hκ₂ hc₁ hc₂
    D₁ D₂ ha hb Y₁ Y₂ X hI₁ hI₂ H₁ H₂ HX hH₁ hH₂ F hF
    (fun u v => hform u u v v) hτ₁ hτ₂ hi

end ClassicalFPP
