import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import AlgebraicFPP.HCSectionThree
import ClassicalFPP.SectionSixProposition62
import ClassicalFPP.SectionSixProposition64
import ClassicalFPP.SectionSixBottomInput
import ClassicalFPP.SectionSixMatchedSpectrum
import ClassicalFPP.SectionSixSelectedMoving

/-! Integral orthogonal modules at the proper content parabolic. -/

noncomputable section
open Langlands.HarishChandra
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option Elab.async false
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
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
local notation "basis₁" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P hθ D Q C hD

variable {α : Weight a} {β : Weight b}
  {X : HC.{0} ρP.pair} {μ : CompactType A₀} (h23 : ABPTV.Theorem23Statement P)
  (hε : ε ≤ 1) (hδ : δ ≤ 1)
  (hα : Antitone α) (hβ : Antitone β)
  (hdim : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε)
  (hX : (ABPTV.inCoordinates ρP X).IsIrreducible) (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)
  (hμ : D.IsHighestWeight μ (integralRows (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD) α β))
  (rule : OrthogonalVectorRule (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD) ε δ)
  (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
  (Λ : Q.C.DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
  (ν : Exponents (smallRow β (zeroLength α) ε δ) δ)

local notation "datum" => retainedDatum hβ hdim ν

variable (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
  (hdom : C.Dominant (fun _ ↦ True) (integralRows (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD) α β + (2 : ℂ) • D.rho))
  (hg : ∀ i, ((signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD) i C.compactGrading).re = integralContents α β ε δ (.inl i))

set_option quotPrecheck false
local notation "data₀" => signatureBottomInput P hθ D Q C hD hε hδ hpos hα hβ hdom hg X μ hX hlow hμ
local notation "ψ" => ((data₀).selectedLevi h23).parameter + Q.rhoU
local notation "values" => fun i ↦ ((basis₁).repr (ψ) i).re

include rule hχ hH hα hβ hε hδ hlow hX hμ in
/-- The integral orthogonal conclusion for the Levi constituent chosen
by Theorem 2.3. The unitary and residual comparisons are at the actual
shifted parameter of that constituent. -/
theorem selected_content_conclusion
    (hstage : SingularizationAt X Q (ψ))
    (hgood : ∀ {B' : Type} [CommRing B'] [HopfAlgebra ℂ B']
      (Q' : ProperThetaStableParabolic P B') [Q'.ambientPair.Presentation], GoodRangeInductionIrreducibilityStatement Q')
    (hpar : RetainedSpectrum α β ε δ (datum) (values))
    (hz : (datum).SplitZero)
    (chains : ∀ i, 0 < integralContents α β ε δ i →
      ∃ T : PositiveChain α β ε δ (values), T.Contains i ∧ T.Located (basis₀) X μ h23)
    (hord : ∀ I, (datum).Admissible I → ∃ T : (datum).Column I,
      T.Realization (basis₀) X μ h23 α β ε δ)
    (hno : ¬ ABPTV.HasProperWeaklyGoodRangeRealization ρP X) (hout : Λ.OutsideFPP) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X) := by
  obtain ⟨hd, hv, _⟩ := matched_spectrum hα hβ hε hδ hdim ν (values) hpar
  have hr : RealRows (basis₀) := signature_real_rows P hθ D hD
  have hgrad := signature_grading_coordinates P hθ D Q C hD hg
  by_contra hn
  have est := positive_estimates_of_factors (e := basis₀) (X := X) (h23 := h23) hr rule hα hβ hμ hlow H hH hε hδ hd chains hn
  obtain ⟨I, hI⟩ := selected_moving_lines P hθ D Q C hD (data₀) h23 hε hδ (datum) hd hz
    (integralContents α β ε δ) (fun _ ↦ rfl) hgrad hv est hstage hgood Λ hχ hno hout
  exact hn (proposition64 (e := basis₀) (X := X) (h23 := h23) (R := datum) hr rule hα hβ hdim hμ hlow H hH hI (hord I hI))

end ClassicalFPP.SectionSix
