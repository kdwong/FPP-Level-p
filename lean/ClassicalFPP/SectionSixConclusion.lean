import ClassicalFPP.SelectedRelativeIrreducible
import ClassicalFPP.SectionSixZeroConclusion
import ClassicalFPP.SectionSixSelectedConclusion
import ClassicalFPP.SectionSixOddSplitFactor
import ClassicalFPP.SectionSixOrdinaryData

/-! Theorem 1.1 for integral orthogonal modules, in the original Cartan coordinates. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option Elab.async false
set_option quotPrecheck false
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix


open Module LieAlgebra ClassicalFPP.SectionThree
variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B V : Type} [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
local notation "basis₁" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P hθ D Q C hD


variable {α : Weight a} {β : Weight b} {X : HarishChandraAction P V} {μ : CompactType A₀}
  (hε : ε ≤ 1) (hδ : δ ≤ 1)
  (hα : Antitone α) (hβ : Antitone β)
  (hdim : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε)
  (hX : X.IsIrreducible) (hlow : D.IsLowest X.compactAction μ)
  (hμ : D.IsHighestWeight μ (integralRows
    (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD) α β))
  (rule : OrthogonalVectorRule
    (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD) ε δ)
  (H : X.InvariantHermitianForm) (hH : H.Nondegenerate)
  (Λ : Q.C.DominantRealParameter) (hχ : X.HasInfinitesimalCharacter Λ.centralCharacter)
  (ν : Exponents (smallRow β (zeroLength α) ε δ) δ)

local notation "datum" => retainedDatum hβ hdim ν

include hα hβ hε hδ hμ hX hlow rule hH hχ in
/-- Conclusion of Section 6. The rows have been oriented so that the
first zero string has the greater real dimension. The parabolic used
to specify the Cartan need agree with the content grading only when
some content is positive. The zero on an odd split factor is deduced
from Hermiticity. -/
theorem sectionSixConclusion
    (h24 : HarishChandraAction.HermitianCriterionStatement.{0,0,0} P)
    (hgood : ∀ {B' : Type} [CommRing B'] [HopfAlgebra ℂ B']
      (Q' : ProperThetaStableParabolic P B'), GoodRangeInductionIrreducibilityStatement Q')
    (hwhole : (∀ i, integralContents α β ε δ i = 0) →
      ∃ x : Dual ℂ Q.C.h, X.HasInfinitesimalCharacter (Q.C.centralCharacter x) ∧
        RetainedSpectrum α β ε δ (datum) (fun i ↦ ((basis₁).repr x i).re))
    (hproper : ¬ (∀ i, integralContents α β ε δ i = 0) →
      ∃ (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
        (hdom : C.Dominant (fun _ ↦ True) (integralRows (basis₀) α β + (2 : ℂ) • D.rho))
        (hg : ∀ i, ((basis₀) i C.compactGrading).re = integralContents α β ε δ (.inl i)),
        let I := signatureBottomInput P hθ D Q C hD hε hδ hpos hα hβ hdom hg X μ hX hlow hμ
        let Z := I.selectedLevi (theorem23 P)
        let ψ := Z.parameter + Q.rhoU
        let v := fun i ↦ ((basis₁).repr ψ i).re
        SingularizationAt X Q ψ ∧ RetainedSpectrum α β ε δ (datum) v ∧
        ((datum).d = 0 → (datum).c % 2 = 1 →
          (datum).OddSplitFactor (Q.leviPairConjugation C.realAdjoint) Z.inducing) ∧
        ∀ i, 0 < integralContents α β ε δ i →
          ∃ T : PositiveChain α β ε δ v, T.Contains i ∧ T.Located (basis₀) X μ (theorem23 P))
    (ordinary : (∃ I, (datum).Admissible I) →
      (datum).OrdinarySeries (basis₀) X μ (theorem23 P) α β ε δ)
    (hno : ¬ X.HasProperWeaklyGoodRangeRealization) (hout : Λ.OutsideFPP) :
    IndefiniteOn H.toForm (X.firstNoncompactLevel D) := by
  have hord : ∀ I, (datum).Admissible I → ∃ T : (datum).Column I,
      T.Realization (basis₀) X μ (theorem23 P) α β ε δ :=
    fun I hi ↦ (ordinary ⟨I, hi⟩).realizes hα hε hδ hlow hμ (retainedDatum_shape hβ hdim ν) hi
  by_cases hzero : ∀ i, integralContents α β ε δ i = 0
  · obtain ⟨x, hx, hs⟩ := hwhole hzero
    exact zero_content_conclusion P hθ D Q C hD (theorem23 P) hε hδ hα hβ hdim hX hlow hμ
      rule H hH Λ hχ ν h24 hzero x hx hs hord hout
  obtain ⟨hpos, hdom, hg, hs, hpar, hsplit, chains⟩ := hproper hzero
  let I := signatureBottomInput P hθ D Q C hD hε hδ hpos hα hβ hdom hg X μ hX hlow hμ
  have hz := selected_split_zero I (theorem23 P) H hH (datum) hsplit
  exact selected_content_conclusion P hθ D Q C hD (theorem23 P) hε hδ hα hβ hdim hX hlow hμ
    rule H hH Λ hχ ν hpos hdom hg hs hgood hpar hz chains hord hno hout

end ClassicalFPP.SectionSix
