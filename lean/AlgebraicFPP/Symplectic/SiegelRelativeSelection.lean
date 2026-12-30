import AlgebraicFPP.Symplectic.QuaternionicNestedSiegel
import AlgebraicFPP.Symplectic.RelativeSelection
import AlgebraicFPP.Symplectic.SelectedParameter

/-! Induction in stages for the quaternionic content and Siegel parabolics. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.SectionThree
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

local notation "K[" r "," t "]" => quaternionicCompactProductCoordinateAlgebra r t
local notation "D[" r "," t "]" => originalQuaternionicCompactWeightData r t
local notation "P[" r "," t "]" => originalQuaternionicSymplecticCartanPair r t

variable {p q : ℕ} (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)

  (X : HC.{0} (quaternionicSymplecticPresentation p q).pair)
  (μ : CompactType (quaternionicCompactProductCoordinateAlgebra p q)) (hX : (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).IsIrreducible)
  (hlow : (originalQuaternionicCompactWeightData p q).IsLowest (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).coaction μ)
  (hμ : (originalQuaternionicCompactWeightData p q).IsHighestWeight μ
    (originalQuaternionicRowWeight p q α β))
  (h23 : ABPTV.Theorem23Statement (originalQuaternionicSymplecticCartanPair p q))
  (i₀ : Fin p ⊕ Fin q)

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
local notation "A" => quaternionicSiegelCompactLeviCoordinateAlgebra p q
private local instance : CommRing A := inferInstance
private local instance : HopfAlgebra ℂ A := inferInstance
local notation "Q" => quaternionicSiegelProperParabolic p q α β hα hβ i₀
local notation "L" => quaternionicSiegelBottomLayerCartan α β hα hβ i₀
local notation "I" => quaternionicSiegelBottomLayerInput α β hα hβ i₀ X μ hX hlow hμ
local notation "Z" => (I).selectedLevi h23
local notation "C" => quaternionicContentBottomLayerCartan α β hα hβ i₀
local notation "I₀" => quaternionicContentBottomLayerInput α β hα hβ i₀ X μ hX hlow hμ
local notation "Z₀" => (C).selectedAtFineParameter (I₀) h23
local notation "N" => siegelNestedData α β hα hβ i₀
local notation "ξ" => @Sub.sub (Module.Dual ℂ (D[p,q]).h) inferInstance
  (originalQuaternionicContentWeight p q α β) ((Q).rhoU.comp (L).includeCompact)

/-- The inducing module for the Siegel parabolic is a subquotient of the
middle degree of normalized induction from the actual content datum. -/
theorem siegel_selected_relative :
    RelativePacketSubquotient (N) (L) (ξ) (Z₀).inducing (Z).inducing :=
  (N).selected_relative (C) (L) (I) (Z₀) (Z) h23
    (quaternionicContentBottomCartan_isLambdaA α β hα hβ i₀)
    (quaternionicContentBottomCartan_contains α β hα hβ i₀)

end ClassicalFPP.SectionFive
