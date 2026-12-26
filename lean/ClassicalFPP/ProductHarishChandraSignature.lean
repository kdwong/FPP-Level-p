import ClassicalFPP.ProductRationalSignature
import ClassicalFPP.RationalFirstLevelTransport

noncomputable section

open WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

universe u

variable {A₁ A₂ g h U V W : Type u} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [LieAlgebra.IsSemisimple ℝ h]
  {P : CartanPair A₁ g} {Q : CartanPair A₂ h}
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {G H : Type*} [Group G] [Group H]
  [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [CompactSpace H]
  [MeasurableSpace H] [BorelSpace H]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The binary signature step of Corollary 10.2 on the original
Harish--Chandra first levels, for a rational tensor identification
and the corresponding invariant-form factorization. -/
theorem indefinite_firstNoncompactLevel_product
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (h₁ : SeparatingPointFamily fun k => (ε₁ k).ofConv)
    (h₂ : SeparatingPointFamily fun l => (ε₂ l).ofConv)
    (κ₁ : G → A₁ →ₐ[ℝ] ℝ) (κ₂ : H → A₂ →ₐ[ℝ] ℝ)
    (hκ₁ : ∀ k, (ε₁ k).ofConv = complexPoint A₁ (κ₁ k))
    (hκ₂ : ∀ l, (ε₂ l).ofConv = complexPoint A₂ (κ₂ l))
    (hc₁ : ∀ z : ℂ ⊗[ℝ] A₁, Continuous fun k => (ε₁ k).ofConv z)
    (hc₂ : ∀ z : ℂ ⊗[ℝ] A₂, Continuous fun l => (ε₂ l).ofConv z)
    (D₁ : CompactWeightData P) (D₂ : CompactWeightData Q)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (X₁ : HarishChandraAction P U) (X₂ : HarishChandraAction Q V)
    (X : HarishChandraAction (productCartanPair P Q) W)
    (hX₁ : X₁.IsIrreducible) (hX₂ : X₂.IsIrreducible)
    (H₁ : X₁.InvariantHermitianForm) (H₂ : X₂.InvariantHermitianForm)
    (HX : X.InvariantHermitianForm) (hH₁ : H₁.toForm ≠ 0) (hH₂ : H₂.toForm ≠ 0)
    (F : letI := productRationalTensor X₁.compactAction X₂.compactAction
      letI := X.compactAction
      TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (U ⊗[ℂ] V) W)
    (hF : Function.Bijective F)
    (hform : ∀ u v, HX.toForm (F (u ⊗ₜ[ℂ] v)) (F (u ⊗ₜ[ℂ] v)) =
      H₁.toForm u u * H₂.toForm v v)
    {τ₁ : CompactType A₁} {τ₂ : CompactType A₂}
    (hτ₁ : D₁.IsLowest X₁.compactAction τ₁) (hτ₂ : D₂.IsLowest X₂.compactAction τ₂)
    (hi : IndefiniteOn H₁.toForm (X₁.firstNoncompactLevel D₁) ∨
      IndefiniteOn H₂.toForm (X₂.firstNoncompactLevel D₂)) :
    IndefiniteOn HX.toForm (X.firstNoncompactLevel (productCompactWeightData D₁ D₂ ha hb)) := by
  let _ := productRationalTensor X₁.compactAction X₂.compactAction
  let _ := X.compactAction
  let B : (U ⊗[ℂ] V) →ₗ⋆[ℂ] (U ⊗[ℂ] V) →ₗ[ℂ] ℂ :=
    (HX.toForm.compl₂ F.toLinearMap).comp F.toLinearMap
  have hdiag (u : U) (v : V) :
      B (u ⊗ₜ[ℂ] v) (u ⊗ₜ[ℂ] v) = H₁.toForm u u * H₂.toForm v v := hform u v
  have hiB : IndefiniteOn B (rationalFirstNoncompactLevel
      (productCompactWeightData D₁ D₂ ha hb)
      (productRationalTensor X₁.compactAction X₂.compactAction)) := by
    rcases hi with hi | hi
    · apply indefinite_rationalFirstNoncompactLevel_left ε₁ ε₂ h₁ h₂ D₁ D₂ ha hb
        X₁.compactAction X₂.compactAction H₁.toForm H₂.toForm B hdiag H₂.property.1 hi hτ₂
      exact H₂.isotypic_nondegenerate ε₂ h₂ κ₂ hκ₂ hc₂
        (H₂.nondegenerate_of_irreducible ε₂ h₂ κ₂ hκ₂ hX₂ hH₂) τ₂
    · apply indefinite_rationalFirstNoncompactLevel_right ε₁ ε₂ h₁ h₂ D₁ D₂ ha hb
        X₁.compactAction X₂.compactAction H₁.toForm H₂.toForm B hdiag H₁.property.1 hi hτ₁
      exact H₁.isotypic_nondegenerate ε₁ h₁ κ₁ hκ₁ hc₁
        (H₁.nondegenerate_of_irreducible ε₁ h₁ κ₁ hκ₁ hX₁ hH₁) τ₁
  exact indefinite_rationalFirstNoncompactLevel_of_bijectiveRationalHom
    (productCompactWeightData D₁ D₂ ha hb)
    (productRationalTensor X₁.compactAction X₂.compactAction) X.compactAction
    F hF B HX.toForm (fun _ => rfl) hiB

end ClassicalFPP
