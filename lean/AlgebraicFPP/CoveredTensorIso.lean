import ClassicalFPP.SectionSevenLeviCover
import ClassicalFPP.CanonicalProductPairTensor

/-! Replacement of the first tensor factor by an isomorphic representation
preserves both covering homomorphisms. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven
open SectionFour SectionFive CategoryTheory Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₁ A₂ B g₁ g₂ g : Type}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₁] [LieAlgebra ℂ g₁] [LieRing g₂] [LieAlgebra ℂ g₂]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [R : P.Presentation]
  {P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁} [R₁ : P₁.Presentation]
  {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [R₂ : P₂.Presentation]
  {Γ : PairConjugation P} {γ₁ : PairConjugation P₁} {γ₂ : PairConjugation P₂}

local notation "Bprod" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)
local notation "Pprod" => productPairCoordinates P₁ P₂
namespace LeviCover

variable {Z : Representations.{0} P} {J J' : Representations.{0} P₁}
  {W : Representations.{0} P₂}
  (L : LeviCover Γ γ₁ γ₂ Z J W)

def productIso : productPairTensor P₁ P₂ L.map.points J W ≅ L.pull := by
  letI := productRationalTensor J.coaction W.coaction
  letI := L.pull.coaction
  let e := LinearEquiv.ofBijective L.tensor.toLinearMap L.bijective
  refine isoOfLinearEquiv e ⟨?_,?_⟩
  · intro x
    have h : L.tensor.toLinearMap.comp ((productPairTensor P₁ P₂ L.map.points J W).action x) =
        (L.pull.action x).comp L.tensor.toLinearMap := by
      apply TensorProduct.ext'
      intro v w
      exact L.action x.1 x.2 v w
    exact LinearMap.congr_fun h
  change L.pull.coact.comp L.tensor.toLinearMap =
    (L.tensor.toLinearMap.rTensor (Bprod)).comp ((productPairTensor P₁ P₂ L.map.points J W).coact)
  unfold Representations.coact
  rw [productPairTensor_coaction]
  exact L.tensor.map_coact.symm

def replaceFirst (e : J' ≅ J) : LeviCover Γ γ₁ γ₂ Z J' W := by
  let E := productPairTensorIso P₁ P₂ L.map.points e (Iso.refl W) ≪≫ L.productIso
  let f : J'.V ⊗[ℂ] W.V →ₗ[ℂ] L.pull.V := linearMap E.hom
  letI := productRationalTensor J'.coaction W.coaction
  letI := L.pull.coaction
  have hf : f.rTensor (Bprod) ∘ₗ (productRationalTensor J'.coaction W.coaction).coact =
      L.pull.coact.comp f := by
    rw [← productPairTensor_coaction P₁ P₂ L.map.points J' W]
    exact (morphism_intertwines E.hom).2.symm
  let T : Hom ℂ (Bprod) (J'.V ⊗[ℂ] W.V) L.pull.V := ⟨f,hf⟩
  refine ⟨L.conjugation,L.compatible,L.map,T,
    ⟨injective_of_mono E.hom,surjective_of_epi E.hom⟩,?_⟩
  intro x y v w
  exact (morphism_intertwines E.hom).1 (x,y) (v ⊗ₜ[ℂ] w)

theorem replaceFirst_lie (e : J' ≅ J) : (L.replaceFirst e).map.lie = L.map.lie := rfl

end LeviCover
end ClassicalFPP.SectionSeven
