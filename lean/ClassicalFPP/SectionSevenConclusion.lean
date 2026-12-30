import AlgebraicFPP.HCHermitianCriterion
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import AlgebraicFPP.HCSectionThree
import ClassicalFPP.SectionSevenApplication
import ClassicalFPP.SectionSevenSelection
import ClassicalFPP.SectionSevenVectorRule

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

variable {α : Weight a} {β : Weight b} {X : HC.{0} ρP.pair} {μ : CompactType A₀}
  (h23 : ABPTV.Theorem23Statement P) (order : ε ≤ δ) (hδ : δ ≤ 1)
  (hα : Antitone α) (hβ : Antitone β) (hX : (ABPTV.inCoordinates ρP X).IsIrreducible)
  (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)
  (hμ : D.IsHighestWeight μ (spinRows
    (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD) α β))
  (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
  (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
  (Λ : Q.C.DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)

include hα hβ order hδ hμ hX hlow hpos hH hχ in
/-- The genuine spin conclusion with the even row first in mixed
parity. In the zero-grading case the original module is the
principal-series constituent. Otherwise the parameter and the zero
block are those of the Levi selected by Theorem 2.3. The unitary
factors, the minimal factor, and the exceptional factor are needed
only at the corresponding signed coordinates. -/
theorem sectionSevenConclusion
    (h24 : ABPTV.HermitianCriterionStatement.{0,0,0} P)
    (hgood : ∀ {B' : Type} [CommRing B'] [HopfAlgebra ℂ B']
      (Q' : ProperThetaStableParabolic P B') [Q'.ambientPair.Presentation], GoodRangeInductionIrreducibilityStatement Q')
    (hwhole : (∀ i, contents α β ε δ i = 0) →
      MinimalInduction (basis₀) X μ h23 α β ε δ (fun i ↦ ((basis₁).repr Λ.val.val i).re))
    (hproper : ¬ (∀ i, contents α β ε δ i = 0) →
      ∃ (hdom : C.Dominant (fun _ ↦ True) (spinRows (basis₀) α β + (2 : ℂ) • D.rho))
        (hg : ∀ i, ((basis₀) i C.compactGrading).re = contents α β ε δ (.inl i)),
        let I := spinBottomInput P hθ D Q C hD (order.trans hδ) hδ hpos hα hβ hdom hg X μ hX hlow hμ
        let Z := I.selectedLevi h23
        let ψ := Z.parameter + Q.rhoU
        let v := fun i ↦ ((basis₁).repr ψ i).re
        let R := lines ((ε + δ) % 2) (contents α β ε δ) v
        SingularizationAt X Q ψ ∧
        (R.d = 0 → R.c % 2 = 1 →
          R.OddSplitFactor (Q.leviPairConjugation C.realAdjoint) Z.inducing) ∧
        PositiveFactors (basis₀) X μ h23 α β ε δ v ∧
        MinimalInduction (basis₀) X μ h23 α β ε δ v ∧
        ExceptionalInduction (basis₀) X μ h23 α β ε δ v)
    (hno : ¬ ABPTV.HasProperWeaklyGoodRangeRealization ρP X) (hout : Λ.OutsideFPP) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X) := by
  have rule := standardSpinVectorRule P hθ D hD (order.trans hδ) hδ hpos C.ambientPoints C.ambientConnected
  have hr : RealRows (basis₀) := signature_real_rows P hθ D hD
  by_cases hz : ∀ i, contents α β ε δ i = 0
  · exact apply_whole (e := basis₀) (X := X) (h23 := h23) hr rule hα hβ hμ hlow H hH
      (hwhole hz) (whole_motion P hθ D Q C hD (order.trans hδ) hδ hα hβ hX H hH Λ hχ h24 hz hout)
  obtain ⟨hdom, hg, data⟩ := hproper hz
  let I := spinBottomInput P hθ D Q C hD (order.trans hδ) hδ hpos hα hβ hdom hg X μ hX hlow hμ
  exact apply_selected (e := basis₀) (X := X) (h23 := h23) hr rule hα hβ hμ hlow H hH
    order hδ data.2.2.1 data.2.2.2.1 data.2.2.2.2
    (selected_constraints P hθ D Q C hD I h23 (order.trans hδ) hδ hg H hH Λ hχ
      data.1 hgood data.2.1 hno hout)

end ClassicalFPP.SectionSeven
