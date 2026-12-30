import AlgebraicFPP.OrthogonalAction
import AlgebraicFPP.HCForms
import AlgebraicFPP.IntegralFamilies
import AlgebraicFPP.IntegralLowest

/-! Section 6 for the simple objects of the given algebraic
orthogonal Harish–Chandra pair. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 570000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionSix
open SectionSeven

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "B₀" => Basis.ofEquivFun
  (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
  (hε : ε ≤ 1) (hδ : δ ≤ 1)
  (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)

def chosenIntegralFamilies (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD) :
    AtLowest D :=
  fun {X} {μ} {_B} [_] [_] Q [_] C hi hlow _ ↦
    IntegralFamilies P hθ D Q C hD hε hδ hpos (X := X) (μ := μ) hi hlow

local notation "W" => chosenIntegralFamilies P hθ D hD hε hδ hpos

/-- Existence of a positive Cartan adapted to a given lowest
compact type, with its corresponding inducing families. -/
def HasIntegralFamilies (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (J : PositiveCartan (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) : Prop :=
  GivenIntegral (D := D) J (chosenIntegralFamilies P hθ D hD hε hδ hpos)

theorem validIntegralFamilies (R : CompactTorusMap D (B₀) 1)
    (hgood : ABPTV.GoodRangeIrreducibility P) :
    ValidIntegral (D := D) (W) := by
  intro X μ B _ _ Q _ C hi hlow Λ H hH hχ
  exact indefinite_of_integralFamilies P hθ D Q C hD hε hδ hpos (X := X) (μ := μ)
    hi hlow R H hH Λ hχ hgood

/-- The first-level conclusion for the orthogonal quotient. -/
theorem firstLevel_integral
    (R : CompactTorusMap D (B₀) 1)
    (J : PositiveCartan (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
    (hgood : ABPTV.GoodRangeIrreducibility (R := ABPTV.ambientPresentation P ha) P)
    (hs : HasIntegralFamilies (ρP := ABPTV.ambientPresentation P ha) P hθ D hD hε hδ hpos J) :
    ABPTV.FirstLevelAssertion ha D J := by
  letI := ABPTV.ambientPresentation P ha
  apply ABPTV.firstLevelAssertion_of_presented ha D J
  have ht : ValidIntegral (D := D) (W) :=
    validIntegralFamilies P hθ D hD hε hδ hpos R hgood
  exact firstLevel_of_lowest (D := D) (P := P) J (W) ht hs

end ClassicalFPP.SectionSix
