import AlgebraicFPP.HCHermitianCriterion
import AlgebraicFPP.HCTheorem23
import AlgebraicFPP.HCFirstLevel
import AlgebraicFPP.HCSectionThree
import AlgebraicFPP.SpinResidual
import AlgebraicFPP.ChamberParameter
import AlgebraicFPP.CompactTorusLowest
import ClassicalFPP.SectionSevenGenuineConclusion

/-! The selected inducing series of Section 7. The infinitesimal
character is evaluated on the adapted positive Cartan. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000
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

variable (order : ε ≤ δ) (hδ : δ ≤ 1)
  (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
  {X : HC.{0} ρP.pair} {μ : CompactType A₀}
  (hX : (ABPTV.inCoordinates ρP X).IsIrreducible) (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)

/-- The ordinary principal series at the zero grading, or the
inducing families for the actual parabolic chosen at a nonzero
grading. In the second case the parameter of every factor is
read from the module selected by Theorem 2.3. -/
def InducingSeries (order : ε ≤ δ) (hδ : δ ≤ 1)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (hX : (ABPTV.inCoordinates ρP X).IsIrreducible) (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)
    (Λ : Q.C.DominantRealParameter) : Prop :=
  ∀ {α : Weight a} {β : Weight b} (hα : Antitone α) (hβ : Antitone β)
      (hμ : D.IsHighestWeight μ (spinRows (basis₀) α β)),
    if ∀ i, contents α β ε δ i = 0 then
      WholeSeries (basis₀) X μ α β ε δ (fun i ↦ ((basis₁).repr Λ.val.val i).re)
    else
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
        ResidualSeries (basis₀) X μ (ABPTV.theorem23 P) α β ε δ v

/-- The nonzero and zero gradings give the same conclusion on
the full first noncompact level of the original representation. -/
theorem indefinite_of_inducingSeries (Λ : Q.C.DominantRealParameter)
    (R : SpinTorus D (B₀)) (hg : R.Genuine X)
    (hor : OrientedHighest (basis₀) ε δ μ)
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (h24 : ABPTV.HermitianCriterionStatement.{0,0,0} P)
    (hgood : ∀ {B' : Type} [CommRing B'] [HopfAlgebra ℂ B']
      (Q' : ProperThetaStableParabolic P B') [Q'.ambientPair.Presentation], GoodRangeInductionIrreducibilityStatement Q')
    (families : InducingSeries P hθ D Q C hD order hδ hpos hX hlow Λ)
    (hno : ¬ ABPTV.HasProperWeaklyGoodRangeRealization ρP X) (hout : Λ.OutsideFPP) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X) := by
  refine genuineSpinConclusion P hθ D Q C hD order hδ R hg hX hlow hor hpos
    H hH Λ hχ h24 hgood ?_ ?_ hno hout
  · intro α β hα hβ hμ hz
    have h := families hα hβ hμ
    rw [if_pos hz] at h
    exact h
  intro α β hα hβ hμ hz
  have h := families hα hβ hμ
  rw [if_neg hz] at h
  obtain ⟨hdom,hg',hs,ho,hp,hr⟩ := h
  exact ⟨hdom,hg',hs,ho,hp,ResidualSeries.inductions C hα hβ (order.trans hδ) hδ hr⟩

end ClassicalFPP.SectionSeven
