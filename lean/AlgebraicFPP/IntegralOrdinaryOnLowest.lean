import AlgebraicFPP.UnitarySummandInputs
import AlgebraicFPP.IntegralZeroOrder
import AlgebraicFPP.IntegralSignatureCartan
import AlgebraicFPP.EvenRows
import AlgebraicFPP.OrthogonalSignatureFactors

/-! The integral orthogonal theorem with only the ordinary series to identify. -/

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


open CompactFactor SectionFour
variable (s : PlaneSigns a b ε δ) {α : Weight a} {β : Weight b}
local notation "e₀" => s.basis (basis₀)
local notation "e₁" => s.fullBasis (basis₁)
local notation "T₀" => ABPTV.theorem23 P

/-- Only the ordinary parameter on the subspace of zero content is
specified. For nonzero grading it is read on the actual fine Levi. -/
def OrdinaryAtIntegralType (hα : Antitone α) (hβ : Antitone β)
    (X : HC.{0} ρP.pair) (μ : CompactType A₀) (Λ : Q.C.DominantRealParameter) : Prop :=
  if ∀ i, integralContents α β ε δ i = 0 then
    IntegralCartan.OrderedSigns (Q := Q) hα hβ (e₀) (e₁) X μ Λ.val.val
  else
    ∃ I : ABPTV.BottomLayerInput C X, I.lowestType = μ ∧
      I.weight = integralRows (e₀) α β ∧
      (∀ i, ((e₁) i Q.grading).re = integralContents α β ε δ i) ∧
      IntegralCartan.OrderedSigns (Q := Q) hα hβ (e₀) (e₁) X μ (C.fineParameter I (T₀))

include hε hδ hpos hX hlow in
theorem indefinite_of_integral_signs
    (K : ABPTV.CompactRealization A₀) (hp : HasSignatureAction P)
    (hu : UnitarySummandInputs)
    (hα : Antitone α) (hβ : Antitone β)
    (hμ : D.IsHighestWeight μ (integralRows (e₀) α β))
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (Λ : Q.C.DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hgood : ABPTV.GoodRangeIrreducibility P)
    (ho : OrdinaryAtIntegralType P hθ D Q C hD s hα hβ X μ Λ)
    (hno : ¬ ABPTV.HasProperWeaklyGoodRangeRealization ρP X) (hout : Λ.OutsideFPP) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X) := by
  let F := integral_cartan P hθ D Q C hD s hε hδ hpos hα hβ
  have he := even_first P hθ D Q C hD s hα hβ
  have he' := even_second P hθ D Q C hD s hα hβ
  unfold OrdinaryAtIntegralType at ho
  by_cases hz : ∀ i, integralContents α β ε δ i = 0
  · rw [if_pos hz] at ho
    exact F.indefinite_at_zero hα hβ hε hδ hX hlow hμ Λ he he' H hH hχ hz ho hgood hno hout
  rw [if_neg hz] at ho
  obtain ⟨I,hi,hw,hg,hs⟩ := ho
  have hc (i : Fin a ⊕ Fin b) :
      ((e₀) i C.compactGrading).re = integralContents α β ε δ (.inl i) := by
    have h := hg (.inl i)
    rw [← C.grading_eq] at h
    exact (congrArg Complex.re (s.full_restrict (basis₁) (basis₀) C.includeCompact i
      (signature_full_dualBasis_restrict_plane (Fin ε) (Fin a) (Fin δ) (Fin b)
        P hθ D Q C hD i) C.compactGrading)).symm.trans h
  have hb := integral_factors_of_inputs P hθ D Q C hD s I (T₀) K hp hu Λ hχ hε hδ
    hα hβ hpos hi ⟨H,hH⟩ hw hc
  exact F.indefinite_at_selected hα hβ hε hδ hlow hμ Λ I he he' H hH hχ hw hg hb hs
    hgood hno hout

end ClassicalFPP.SectionSix
