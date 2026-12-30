import AlgebraicFPP.Symplectic.ParabolicDetection
import ClassicalFPP.SectionFiveQuaternionicOrdinaryReciprocity

/-! Detection on the quaternionic parabolic, uniformly in the split element. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CartanPair

universe u
variable {A₀ B g₀ l : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]

variable {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
    {M : GKCoordinates B l} [M.Presentation]
    {N : OrdinaryInduction.NormalizedData P.pairCoordinates M}

theorem AllParameterEvaluations.detects (hb : P.AllParameterEvaluations M N) :
    P.DetectsOnParabolic M N N.parabolicData.compact.coordinate :=
  P.detection_on_parabolic M N hb rfl

end ClassicalFPP.CartanPair

namespace ClassicalFPP.SectionFive

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

variable (s m : ℕ) (d : Fin s → ℝ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "M" => quaternionicResidualOrdinaryLeviPair s m d

private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε
  (signaturePlaneSign_square (Fin (s + m)) (Fin s))
private local instance : IsKilling ℂ G := isKilling_complexification
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance

private local instance : (M).Presentation := quaternionicResidualOrdinaryLeviPresentation s m d

attribute [local irreducible] quaternionicResidualOrdinaryNormalizedData

abbrev quaternionicDetectionOnParabolic :=
  CartanPair.AllParameterEvaluations.detects
    (quaternionicResidualOrdinaryParameterEvaluation_bijective s m d)

end ClassicalFPP.SectionFive
