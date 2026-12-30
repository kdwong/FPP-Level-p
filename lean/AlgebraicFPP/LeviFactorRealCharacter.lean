import SharedGK.Modules.Basic
import AlgebraicFPP.LeviFactorCoroot
import AlgebraicFPP.CartanFactorCharacter
import AlgebraicFPP.CoverFirstCharacter
import ClassicalFPP.SectionSixDominantCharacter

/-! Infinitesimal character on a semisimple factor of a covering of the Levi. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven.LeviCover

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A g} {Q : ProperThetaStableParabolic P B}
  {L S : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
  [LieRing S] [LieAlgebra ℂ S]
  [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]
  {A₁ A₂ : Type} [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  {P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) L} [P₁.Presentation]
  {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) S} [P₂.Presentation]
  {Γ : PairConjugation Q.leviPair} {γ₁ : PairConjugation P₁} {γ₂ : PairConjugation P₂}
  {Z : Representations.{0} Q.leviPair} {J : Representations.{0} P₁} {W : Representations.{0} P₂}
  (M : LeviCover Γ γ₁ γ₂ Z J W)

attribute [local instance 100] LieRing.ofAssociativeRing

include M in
/-- The normalized parameter restricts to the real root span of the
first semisimple factor. Its dominant representative gives the character
of that factor, even when the compact covering has a central kernel. -/
theorem first_real_character (hw : Nontrivial W.V)
    {ψ : Module.Dual ℂ Q.C.h} (hψ : ψ ∈ Q.C.rootSystem.rootSpan ℝ)
    (hZ : Q.HasLeviInfinitesimalCharacter Z ψ) :
    ∃ T : PositiveCartan L, T.HasRealInfinitesimalCharacter J.action := by
  obtain ⟨T,⟨F⟩⟩ := CartanFactor.exists_first (Q := Q) M.map.lie
  obtain ⟨Λ,hΛ⟩ := SectionSix.dominant_character_of_real_weight T
    ⟨_,F.real_restriction hψ⟩
  refine ⟨T,Λ,?_⟩
  rw [hΛ]
  exact M.first_character hw (F.character Z ψ hZ)

end ClassicalFPP.SectionSeven.LeviCover
