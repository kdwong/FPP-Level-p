import SharedGK.Modules.Basic
import AlgebraicFPP.OrthogonalAction
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCFirstLevel
import AlgebraicFPP.HCSectionThree
import AlgebraicFPP.IntegralSeries
import AlgebraicFPP.IntegralSignatureCartan
import AlgebraicFPP.OrientedWeights

/-! Section 6 on the original real orthogonal signature. The
interchange is made after the choice of a lowest compact type,
according to the dimensions of the two zero strings. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 760000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "basis₁" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P hθ D Q C hD

open ClassicalFPP.SectionThree

local notation "B₀" => Basis.ofEquivFun
  (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
  (hε : ε ≤ 1) (hδ : δ ≤ 1)
  (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
  {X : HC.{0} ρP.pair} {μ : CompactType A₀}
  (hX : (ABPTV.inCoordinates ρP X).IsIrreducible) (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)

/-- Family identifications in the order required by the
retained group. There is no ordering condition on the two
original rows. -/
def IntegralFamilies (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (hX : (ABPTV.inCoordinates ρP X).IsIrreducible) (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ) : Prop :=
  ∀ (s : PlaneSigns a b ε δ) {α : Weight a} {β : Weight b} (hα : Antitone α) (hβ : Antitone β)
      (hμ : D.IsHighestWeight μ (integralRows (s.basis (basis₀)) α β)),
    let F := integral_cartan P hθ D Q C hD s hε hδ hpos hα hβ
    if h : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε then
      F.Series hβ h hX hlow hμ
    else
      F.swap.Series hα (le_of_not_ge h) hX hlow
        (by rw [swap_integralRows]; exact hμ)

/-- The integral signature argument needs a description of this
lowest type alone. It applies to integral types on covers as well. -/
theorem indefinite_of_integralRows
    (hrow : ∃ s : PlaneSigns a b ε δ, ∃ α β, Antitone α ∧ Antitone β ∧
      D.IsHighestWeight μ (integralRows (s.basis (basis₀)) α β))
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (Λ : Q.C.DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hgood : ABPTV.GoodRangeIrreducibility P)
    (families : IntegralFamilies P hθ D Q C hD hε hδ hpos hX hlow)
    (hno : ¬ ABPTV.HasProperWeaklyGoodRangeRealization ρP X) (hout : Λ.OutsideFPP) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X) := by
  obtain ⟨s,α,β,hα,hβ,hμ⟩ := hrow
  let F := integral_cartan P hθ D Q C hD s hε hδ hpos hα hβ
  have hs := families s hα hβ hμ
  by_cases hd : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε
  · rw [dif_pos hd] at hs
    exact F.indefinite hε hδ hα hβ hd hX hlow hμ H hH Λ hχ hgood hs hno hout
  rw [dif_neg hd] at hs
  have hm : D.IsHighestWeight μ (integralRows (swapRows (s.basis (basis₀))) β α) := by
    rw [swap_integralRows]
    exact hμ
  exact F.swap.indefinite hδ hε hβ hα (le_of_not_ge hd) hX hlow hm H hH Λ hχ
    hgood hs hno hout

/-- Indefiniteness in the integral case for an arbitrary
lowest type of an irreducible representation. -/
theorem indefinite_of_integralFamilies
    (R : CompactTorusMap D (B₀) 1)
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (Λ : Q.C.DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hgood : ABPTV.GoodRangeIrreducibility P)
    (families : IntegralFamilies P hθ D Q C hD hε hδ hpos hX hlow)
    (hno : ¬ ABPTV.HasProperWeaklyGoodRangeRealization ρP X) (hout : Λ.OutsideFPP) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X) := by
  exact indefinite_of_integralRows P hθ D Q C hD hε hδ hpos hX hlow
    (integral_rows P hθ D Q C hD hε hδ hpos R μ) H hH Λ hχ hgood families hno hout

end ClassicalFPP.SectionSix
