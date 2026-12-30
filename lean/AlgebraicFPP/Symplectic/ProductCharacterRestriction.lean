import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourRestrictedPairCharacter
import AlgebraicFPP.AlgebraicCover
import ClassicalFPP.CanonicalProductPair

/-! Restriction of an algebraic character to each factor of a
covered product, with its differential on the original Lie algebra. -/

noncomputable section
open ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 670000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open SectionFour

open private leftProductPair_inl rightProductPair_inr from ClassicalFPP.ProductPairRestrictions
namespace PairCharacter
variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing h] [LieAlgebra ℂ h] {P : GKCoordinates A g} {Q : GKCoordinates B h}

def alongCover (χ : PairCharacter P) (F : AlgebraicCover P Q) : PairCharacter Q := by
  let R := coordinateRestrictedPair P F.coordinates
  let η : PairCharacter R := restrictPairCharacterCompact χ F.coordinates
    ⟨⟨coordinateTangentMap F.coordinates,coordinateTangentMap_functional F.coordinates,rfl⟩,rfl⟩
  refine restrictPairCharacterLie η F.lie.toLieHom ⟨LieHom.ext F.inclusion,?_⟩
  apply colinear_of_algebraicPoints F.points (c := Q.adjoint) (d := R.adjoint)
    F.lie.toLinearEquiv.toLinearMap
  intro k x
  change F.lie (atPoint k Q.adjoint x) =
    atPoint k (corestrictRationalComodule F.coordinates.toCoalgHom P.adjoint) (F.lie x)
  rw [pairCoordinate_corestrict_atPoint]
  exact F.adjoint k x

section Product
variable {D E : Type} [CommRing D] [HopfAlgebra ℝ D] [CommRing E] [HopfAlgebra ℝ E]
  (P₁ : GKCoordinates (ℂ ⊗[ℝ] D) g) (P₂ : GKCoordinates (ℂ ⊗[ℝ] E) h)

def firstFactor (χ : PairCharacter (B := ℂ ⊗[ℝ] (D ⊗[ℝ] E)) (productPairCoordinates P₁ P₂)) :
    PairCharacter P₁ := by
  let r := productPairCoordinates_leftRestriction P₁ P₂
  let θ : PairCharacter (B := ℂ ⊗[ℝ] D) (leftProductPair (h := h) P₁) :=
    restrictPairCharacterCompact χ r.coordinate
      ⟨⟨r.tangent,fun z ↦ (r.tangent_eq z).symm,r.inclusion_eq.symm⟩,by apply TauCeti.Comodule.ext; exact r.adjoint_eq⟩
  exact restrictPairCharacterLie θ (LieHom.inl ℂ g h) ⟨rfl,leftProductPair_inl P₁⟩

theorem firstFactor_differential (χ : PairCharacter (B := ℂ ⊗[ℝ] (D ⊗[ℝ] E)) (productPairCoordinates P₁ P₂)) (x : g) :
    (firstFactor P₁ P₂ χ).differential x = χ.differential (x,0) := rfl

def secondFactor (χ : PairCharacter (B := ℂ ⊗[ℝ] (D ⊗[ℝ] E)) (productPairCoordinates P₁ P₂)) :
    PairCharacter P₂ := by
  let r := productPairCoordinates_rightRestriction P₁ P₂
  let θ : PairCharacter (B := ℂ ⊗[ℝ] E) (rightProductPair (g := g) P₂) :=
    restrictPairCharacterCompact χ r.coordinate
      ⟨⟨r.tangent,fun z ↦ (r.tangent_eq z).symm,r.inclusion_eq.symm⟩,by apply TauCeti.Comodule.ext; exact r.adjoint_eq⟩
  exact restrictPairCharacterLie θ (LieHom.inr ℂ g h) ⟨rfl,rightProductPair_inr P₂⟩

theorem secondFactor_differential (χ : PairCharacter (B := ℂ ⊗[ℝ] (D ⊗[ℝ] E)) (productPairCoordinates P₁ P₂)) (y : h) :
    (secondFactor P₁ P₂ χ).differential y = χ.differential (0,y) := rfl

end Product

theorem alongCover_differential (χ : PairCharacter P) (F : AlgebraicCover P Q) (x : h) :
    (χ.alongCover F).differential x = χ.differential (F.lie x) := rfl

end PairCharacter
end ClassicalFPP
