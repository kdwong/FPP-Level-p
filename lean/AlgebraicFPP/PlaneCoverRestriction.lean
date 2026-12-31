import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRestrictedModule
import ClassicalFPP.SectionSevenLeviCover

/-! Passage to one simple ideal in a product covering of the real Levi. -/
set_option Elab.async false
noncomputable section
open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionFive
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1150000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
variable {A₁ A₂ B g₁ g₂ g : Type}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₁] [LieAlgebra ℂ g₁] [LieRing g₂] [LieAlgebra ℂ g₂]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation]
  {P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁} [P₁.Presentation] {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [P₂.Presentation]
  {Γ : PairConjugation P} {γ₁ : PairConjugation P₁} {γ₂ : PairConjugation P₂}
  {Z : Representations.{0} P} {J : Representations.{0} P₁} {W : Representations.{0} P₂}


theorem LeviCover.multiple (L : LeviCover Γ γ₁ γ₂ Z J W) (hz : Nontrivial Z.V) :
    (RestrictedModule.along Z (fun x ↦ L.map.lie (x,0))).IsMultiple J := by
  letI := productRationalTensor J.coaction W.coaction
  letI := (L.map.pull Z).coaction
  refine ⟨hz,W.V,inferInstance,inferInstance,L.tensor.toLinearMap,L.bijective,?_⟩
  intro x v w
  have e := L.action x 0 v w
  rw [map_zero,LinearMap.zero_apply,TensorProduct.tmul_zero,add_zero] at e
  exact e

#print axioms LeviCover.multiple
end ClassicalFPP.SectionSeven
