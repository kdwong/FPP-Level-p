import AlgebraicFPP.HCHermitianCriterion
import AlgebraicFPP.HCTheorem23
import AlgebraicFPP.HCFirstLevel
import AlgebraicFPP.HCSectionThree
import ClassicalFPP.SelectedRelativeIrreducible
import ClassicalFPP.SectionSevenConclusion
import ClassicalFPP.SectionSevenWholeInduction

/-! Section 7. The genuine case of Theorem 1.1, in algebraic
Harish--Chandra modules. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1850000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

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

/-- The genuine case for an algebraic Harish--Chandra module.
The element of the kernel represented by a full rotation acts by
minus the identity. For an even compact factor the orientation
is chosen at the terminal coordinate of the lowest type. The selected
Levi is taken from Theorem 2.3. -/
theorem genuineSpinConclusion
    {X : HC.{0} ρP.pair} {μ : CompactType A₀}
    (order : ε ≤ δ) (hδ : δ ≤ 1)
    (R : SpinTorus D (B₀)) (hgenuine : R.Genuine X)
    (hX : (ABPTV.inCoordinates ρP X).IsIrreducible) (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)
    (hor : OrientedHighest (basis₀) ε δ μ)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (Λ : Q.C.DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (h24 : ABPTV.HermitianCriterionStatement.{0,0,0} P)
    (hgood : ∀ {B' : Type} [CommRing B'] [HopfAlgebra ℂ B']
      (Q' : ProperThetaStableParabolic P B') [Q'.ambientPair.Presentation], GoodRangeInductionIrreducibilityStatement Q')
    (hwhole : ∀ {α : Weight a} {β : Weight b}, Antitone α → Antitone β →
      D.IsHighestWeight μ (spinRows (basis₀) α β) →
      (∀ i, contents α β ε δ i = 0) →
      WholeSeries (basis₀) X μ α β ε δ (fun i ↦ ((basis₁).repr Λ.val.val i).re))
    (hproper : ∀ {α : Weight a} {β : Weight b} (hα : Antitone α) (hβ : Antitone β)
      (hμ : D.IsHighestWeight μ (spinRows (basis₀) α β)),
      ¬ (∀ i, contents α β ε δ i = 0) →
      ∃ (hdom : C.Dominant (fun _ ↦ True) (spinRows (basis₀) α β + (2 : ℂ) • D.rho))
        (hg : ∀ i, ((basis₀) i C.compactGrading).re = contents α β ε δ (.inl i)),
        let I := spinBottomInput P hθ D Q C hD (order.trans hδ) hδ hpos hα hβ hdom hg X μ hX hlow hμ
        let Z := I.selectedLevi (ABPTV.theorem23 P)
        let ψ := Z.parameter + Q.rhoU
        let v := fun i ↦ ((basis₁).repr ψ i).re
        let R := lines ((ε + δ) % 2) (contents α β ε δ) v
        SingularizationAt X Q ψ ∧
        (R.d = 0 → R.c % 2 = 1 →
          R.OddSplitFactor (Q.leviPairConjugation C.realAdjoint) Z.inducing) ∧
        PositiveFactors (basis₀) X μ (ABPTV.theorem23 P) α β ε δ v ∧
        MinimalInduction (basis₀) X μ (ABPTV.theorem23 P) α β ε δ v ∧
        ExceptionalInduction (basis₀) X μ (ABPTV.theorem23 P) α β ε δ v)
    (hno : ¬ ABPTV.HasProperWeaklyGoodRangeRealization ρP X) (hout : Λ.OutsideFPP) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X) := by
  obtain ⟨α, β, hα, hβ, hμ⟩ :=
    oriented_genuine_rows P hθ D hD C (order.trans hδ) hδ hpos R hgenuine hlow.1 hor
  exact sectionSevenConclusion P hθ D Q C hD (ABPTV.theorem23 P) order hδ hα hβ hX hlow hμ hpos H hH Λ hχ
    h24 hgood (fun hz ↦ whole_minimal_induction P hθ D hD C (ABPTV.theorem23 P) (order.trans hδ) hδ hpos hα hβ
      hz (hwhole hα hβ hμ hz)) (hproper hα hβ hμ) hno hout

end ClassicalFPP.SectionSeven
