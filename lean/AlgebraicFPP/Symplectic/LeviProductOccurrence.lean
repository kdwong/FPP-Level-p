import ClassicalFPP.LeviCompactTypeCorestriction
import ClassicalFPP.SectionFiveResidualTransfer
import ClassicalFPP.SectionFourOriginalProductHighestFactors

/-! Occurrence of the two compact factors of an external tensor product. -/

noncomputable section

open Langlands.HarishChandra Langlands.RealCoveringGroups
open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option maxRecDepth 2048

namespace ClassicalFPP.SectionThree

open SectionFour


variable {A₁ A₂ B g₁ g₂ g : Type}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₁] [LieAlgebra ℂ g₁] [LieRing g₂] [LieAlgebra ℂ g₂]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [R : P.Presentation]
  {P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁} [R₁ : P₁.Presentation] {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [R₂ : P₂.Presentation]

local notation "Bprod" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)
local notation "Pprod" => productPairCoordinates P₁ P₂


namespace LeviProductPresentation

open SectionFive

variable {Γ : PairConjugation P} {γ₁ : PairConjugation P₁} {γ₂ : PairConjugation P₂}
  {Z : Representations.{0} P} {J : Representations.{0} P₁} {W : Representations.{0} P₂}
  (L : LeviProductPresentation Γ γ₁ γ₂ Z J W)

/-- An irreducible compact type in product coordinates occurs exactly
when its two factors occur. -/
theorem occurs_product_iff (pts : CompactRealization γ₁) (real : CompactRealization γ₂)
    {δ : CompactType A₁} {σ : CompactType A₂} {U : CompactType (A₁ ⊗[ℝ] A₂)}
    (hu : IsRationalProductCompactType δ σ U) :
    (productLeviCompactType L.coordinates U).Occurs Z.coaction ↔
      δ.Occurs J.coaction ∧ σ.Occurs W.coaction := by
  obtain ⟨ε₁,s₁,_,_⟩ := pts
  obtain ⟨ε₂,s₂,_,_⟩ := real
  let ρ : RationalRepresentation (A₁ ⊗[ℝ] A₂) Z.V :=
    corestrictRationalComodule (C := B) (D := Bprod)
      L.coordinates.toBialgHom.toCoalgHom Z.coaction
  have ho : (productLeviCompactType L.coordinates U).Occurs Z.coaction ↔ U.Occurs ρ := by
    have h := LeviCompactType.occurs_corestrict_iff L.coordinates.symm.toBialgHom.toCoalgHom
      L.coordinates.symm.injective ⟨U.dim,U.action,U.simple⟩ ρ
    simp only [ρ,corestrictRationalComodule_equiv_cancel] at h
    exact h
  obtain ⟨φ,hφ⟩ := hu
  exact ho.trans ((compactType_occurs_bijective_rationalHom_iff L.productModule.coaction
    ρ L.intoOriginal L.into_bijective U).symm.trans
      ((compactType_occurs_bijective_rationalHom_iff (productRationalTensor J.coaction W.coaction)
        L.productModule.coaction L.into_tensor L.tensor_bijective U).symm.trans
          (occurs_productRationalTensor_iff ε₁ ε₂ s₁ s₂ δ σ U φ hφ J.coaction W.coaction)))

end LeviProductPresentation
end ClassicalFPP.SectionThree
