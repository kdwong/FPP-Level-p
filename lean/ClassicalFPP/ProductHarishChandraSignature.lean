import AlgebraicFPP.HCLevelCoaction
import AlgebraicFPP.Symplectic.Scalar
import ClassicalFPP.ProductRationalSignature
import ClassicalFPP.RationalFirstLevelTransport

noncomputable section
open Langlands.HarishChandra

open WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

universe u

variable {A₁ A₂ g h : Type u} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [LieAlgebra.IsSemisimple ℝ h]
  {P : CartanPair A₁ g} [ρ₁ : P.pairCoordinates.Presentation] {Q : CartanPair A₂ h} [ρ₂ : Q.pairCoordinates.Presentation]
  [ρ : (productCartanPair P Q).pairCoordinates.Presentation]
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
    (X₁ : HC.{u} ρ₁.pair) (X₂ : HC.{u} ρ₂.pair)
    (X : HC.{u} ρ.pair)
    (hX₁ : (ABPTV.inCoordinates (P := P.pairCoordinates) ρ₁ X₁).IsIrreducible) (hX₂ : (ABPTV.inCoordinates (P := Q.pairCoordinates) ρ₂ X₂).IsIrreducible)
    (H₁ : ABPTV.InvariantHermitianForm (P := P) ρ₁ X₁) (H₂ : ABPTV.InvariantHermitianForm (P := Q) ρ₂ X₂)
    (HX : ABPTV.InvariantHermitianForm (P := (productCartanPair P Q)) ρ X) (hH₁ : H₁.toForm ≠ 0) (hH₂ : H₂.toForm ≠ 0)
    (F : letI := productRationalTensor (ABPTV.inCoordinates (P := P.pairCoordinates) ρ₁ X₁).coaction (ABPTV.inCoordinates (P := Q.pairCoordinates) ρ₂ X₂).coaction
      letI := (ABPTV.inCoordinates (P := (productCartanPair P Q).pairCoordinates) ρ X).coaction
      TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (X₁.obj.V ⊗[ℂ] X₂.obj.V) X.obj.V)
    (hF : Function.Bijective F)
    (hform : ∀ u v, HX.toForm (F (u ⊗ₜ[ℂ] v)) (F (u ⊗ₜ[ℂ] v)) =
      H₁.toForm u u * H₂.toForm v v)
    {τ₁ : CompactType A₁} {τ₂ : CompactType A₂}
    (hτ₁ : D₁.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρ₁ X₁).coaction τ₁) (hτ₂ : D₂.IsLowest (ABPTV.inCoordinates (P := Q.pairCoordinates) ρ₂ X₂).coaction τ₂)
    (hi : IndefiniteOn H₁.toForm (ABPTV.firstLevel ρ₁ D₁ X₁) ∨
      IndefiniteOn H₂.toForm (ABPTV.firstLevel ρ₂ D₂ X₂)) :
    IndefiniteOn HX.toForm (ABPTV.firstLevel ρ (productCompactWeightData D₁ D₂ ha hb) X) := by
  rw [ABPTV.firstLevel_coaction ρ₁ D₁ X₁, ABPTV.firstLevel_coaction ρ₂ D₂ X₂] at hi
  rw [ABPTV.firstLevel_coaction ρ _ X]
  let _ := productRationalTensor (ABPTV.inCoordinates (P := P.pairCoordinates) ρ₁ X₁).coaction (ABPTV.inCoordinates (P := Q.pairCoordinates) ρ₂ X₂).coaction
  let _ := (ABPTV.inCoordinates (P := (productCartanPair P Q).pairCoordinates) ρ X).coaction
  let B : (X₁.obj.V ⊗[ℂ] X₂.obj.V) →ₗ⋆[ℂ] (X₁.obj.V ⊗[ℂ] X₂.obj.V) →ₗ[ℂ] ℂ :=
    (HX.toForm.compl₂ F.toLinearMap).comp F.toLinearMap
  have hdiag (u : X₁.obj.V) (v : X₂.obj.V) :
      B (u ⊗ₜ[ℂ] v) (u ⊗ₜ[ℂ] v) = H₁.toForm u u * H₂.toForm v v := hform u v
  have hiB : IndefiniteOn B (rationalFirstNoncompactLevel
      (productCompactWeightData D₁ D₂ ha hb)
      (productRationalTensor (ABPTV.inCoordinates (P := P.pairCoordinates) ρ₁ X₁).coaction (ABPTV.inCoordinates (P := Q.pairCoordinates) ρ₂ X₂).coaction)) := by
    rcases hi with hi | hi
    · apply indefinite_rationalFirstNoncompactLevel_left ε₁ ε₂ h₁ h₂ D₁ D₂ ha hb
        (ABPTV.inCoordinates (P := P.pairCoordinates) ρ₁ X₁).coaction (ABPTV.inCoordinates (P := Q.pairCoordinates) ρ₂ X₂).coaction H₁.toForm H₂.toForm B hdiag H₂.property.1 hi hτ₂
      exact H₂.isotypic_nondegenerate ε₂ h₂ κ₂ hκ₂ hc₂
        (H₂.nondegenerate_of_irreducible ε₂ h₂ κ₂ hκ₂ hX₂ hH₂) τ₂
    · apply indefinite_rationalFirstNoncompactLevel_right ε₁ ε₂ h₁ h₂ D₁ D₂ ha hb
        (ABPTV.inCoordinates (P := P.pairCoordinates) ρ₁ X₁).coaction (ABPTV.inCoordinates (P := Q.pairCoordinates) ρ₂ X₂).coaction H₁.toForm H₂.toForm B hdiag H₁.property.1 hi hτ₁
      exact H₁.isotypic_nondegenerate ε₁ h₁ κ₁ hκ₁ hc₁
        (H₁.nondegenerate_of_irreducible ε₁ h₁ κ₁ hκ₁ hX₁ hH₁) τ₁
  exact indefinite_rationalFirstNoncompactLevel_of_bijectiveRationalHom
    (productCompactWeightData D₁ D₂ ha hb)
    (productRationalTensor (ABPTV.inCoordinates (P := P.pairCoordinates) ρ₁ X₁).coaction (ABPTV.inCoordinates (P := Q.pairCoordinates) ρ₂ X₂).coaction) (ABPTV.inCoordinates (P := (productCartanPair P Q).pairCoordinates) ρ X).coaction
    F hF B HX.toForm (fun _ => rfl) hiB

end ClassicalFPP
