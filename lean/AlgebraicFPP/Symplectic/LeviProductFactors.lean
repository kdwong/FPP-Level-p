import AlgebraicFPP.Symplectic.RealizedCoordinates
import AlgebraicFPP.Symplectic.LeviProductCoordinates
import AlgebraicFPP.CompactRealization
import ClassicalFPP.SectionFiveResidualTransfer
import ClassicalFPP.SectionFourReductiveTensorDecomposition

/-! Irreducible factors of a module for a Levi presented as a direct product. -/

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

namespace LeviProductCoordinates
variable {Γ : PairConjugation P} {γ₁ : PairConjugation P₁} {γ₂ : PairConjugation P₂}
  (E : LeviProductCoordinates Γ γ₁ γ₂)

/-- An irreducible Harish-Chandra module of the Levi is a tensor
product in the prescribed coordinates. Neither factor, nor any
intertwining map, is part of the choice of those coordinates. -/
theorem factors (K : ABPTV.CompactRealization A₁) [SecondCountableTopology K.K]
    (m : SectionFive.CompactRealization γ₂)
    (X : Representations.{0} P) (hc : X.IsHarishChandra) (hi : X.IsIrreducible) :
    ∃ (Y : HC.{0} R₁.pair) (W : HC.{0} R₂.pair)
      (L : LeviProductPresentation Γ γ₁ γ₂ X
        (ABPTV.inCoordinates R₁ Y) (ABPTV.inCoordinates R₂ W)),
      (ABPTV.inCoordinates R₁ Y).IsIrreducible ∧
      (ABPTV.inCoordinates R₂ W).IsIrreducible ∧
      L.coordinates = E.coordinates ∧ L.lie = E.lie := by
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  obtain ⟨ε₂,sep₂,cont₂,_⟩ := m
  have hp : AlgebraicPointsSeparate (Bprod) := by
    intro a b h
    exact productPointHom_separating A₁ A₂ K.complexPoints ε₂ K.separating sep₂
      a b fun _ ↦ h _
  obtain ⟨U,hU,hfin,G,hG,hG₁,hG₂⟩ := realized_coordinates
    (B := B) (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) P (productPairCoordinates P₁ P₂)
    E.coordinates E.lie E.inclusion E.adjoint hp X hi hc
  obtain ⟨J,W,hJ,iJ,hW,iW,F,hF,hLie⟩ :=
    reductiveProduct_rational_tensor_decomposition P₁ P₂ U hU hfin
      K.complexPoints ε₂ K.separating sep₂ K.regular cont₂
  let Y₁ : HC.{0} R₁.pair := ⟨J,J.isHC_iff.mpr hJ⟩
  let Y₂ : HC.{0} R₂.pair := ⟨W,W.isHC_iff.mpr hW⟩
  let L : LeviProductPresentation Γ γ₁ γ₂ X J W :=
    { coordinates := E.coordinates
      lie := E.lie
      conjugation := E.conjugation
      lie_conjugation := E.lie_conjugation
      compact_conjugation := E.compact_conjugation
      product_conjugation := E.product_conjugation
      productModule := U
      intoOriginal := G
      into_bijective := hG
      into_lie := hG₁
      into_compact := hG₂
      into_tensor := F
      tensor_bijective := hF
      tensor_lie := hLie }
  exact ⟨Y₁,Y₂,L,iJ,iW,rfl,rfl⟩

end LeviProductCoordinates
end ClassicalFPP.SectionThree
