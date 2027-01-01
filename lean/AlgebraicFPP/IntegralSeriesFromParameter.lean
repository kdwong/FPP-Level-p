import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralSeriesAtFrame
import AlgebraicFPP.IntegralParameterCorrespondence

/-! Application of the ordinary correspondence at the retained Cartan parameter. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1120000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes SectionSeven
attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule OrthogonalReflection
open SectionSeven SectionSeven.SignedOrder
namespace OrthogonalAxes

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A : Type} [CommRing A] [HopfAlgebra ℝ A] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  [ρ : P.pairCoordinates.Presentation]

local notation "G" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
variable (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
    {R : IntegralDatum}
    (f : RealFrame (CompactRowIndex (Fin ε) (Fin a)) (CompactRowIndex (Fin δ) (Fin b)) (R.c+R.d) R.c)

variable (hf : 0 < R.f)

open IntegralDatum RowRotation BlockAxes WithConv
variable {P hθ f}
namespace LineAxes

variable (hp : HasSignatureAction P)
    (hc : ∀ z : ℂ ⊗[ℝ] A, z*z=z → z=0 ∨ z=1)
    (K : ABPTV.CompactRealization A) (hr : P.AdjointDefinedOverReal)
    (E : CompactWeightData P)
open OrdinaryInduction SectionFour Langlands.HarishChandra PlaneFlags Module
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
variable {m n ε₁ δ₁ : ℕ} {α : SectionSix.Weight m} {β : Weight n}
  {A₀ g₂ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₂] [LieAlgebra ℝ g₂]
  [FiniteDimensional ℝ g₂] [IsSemisimple ℝ g₂] [IsKilling ℂ (ℂ ⊗[ℝ] g₂)]
  {P₀ : CartanPair A₀ g₂} [ρP₀ : P₀.pairCoordinates.Presentation] {D₀ : CompactWeightData P₀} {X : HC.{0} ρP₀.pair}
  {e : Basis (Fin m ⊕ Fin n) ℂ (Dual ℂ D₀.h)} {μ : CompactType A₀}
  {h23 : ABPTV.Theorem23Statement P₀}

open CategoryTheory (Simple)
variable (hα : Antitone α) (hβ : Antitone β)
  (hdim : 2 * zeroLength β + δ₁ ≤ 2 * zeroLength α + ε₁)
  (ν : Exponents (smallRow β (zeroLength α) ε₁ δ₁) δ₁)

local notation "R₁" => retainedDatum hβ hdim ν

include hα hr hp hc in
theorem series_from_parameter [PreconnectedSpace K.K]
    (hf : 0 < (R₁).f)
    (h24 : ABPTV.HermitianCriterionStatement.{0,0,0} P)
    (e' : Basis (Fin (zeroLength α) ⊕ Fin (retainedRank β (zeroLength α) ε₁ δ₁)) ℂ (Dual ℂ E.h))
    (r : D₀.h →ₗ[ℂ] E.h)
    (cartan : TailCartan e e' (SectionFive.zeroLength_le α) (retained_le β (zeroLength α) ε₁ δ₁) r)
    (Y : HC.{0} ρ.pair) (hY : Simple Y)
    (hb : IntegralPlanes D₀ e)
    (F : RetainedPositions D₀ X μ (integralRows e α β) h23 E r
      (integralRows e' (tailWeight α (SectionFive.zeroLength_le α))
        (smallRow β (zeroLength α) ε₁ δ₁)) hr (ABPTV.inCoordinates ρ Y))
    (hn : E.HasKillingNorm)
    (hE : E.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)
    (t : SpinTorus E (Basis.ofEquivFun
      (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P E hθ hE)))
    (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hχ : ∃ C : PositiveCartan G, C.HasRealInfinitesimalCharacter (ABPTV.inCoordinates ρ Y).action)
    (τ : CompactType A) (hmin : E.IsLowest (ABPTV.inCoordinates ρ Y).coaction τ)
    (hτ : E.IsHighestWeight τ
      (integralRows e' (tailWeight α (SectionFive.zeroLength_le α))
        (smallRow β (zeroLength α) ε₁ δ₁)))
    (S : PlaneSigns a b ε δ)
    {z : Placements a b ε δ (zeroLength α) (retainedRank β (zeroLength α) ε₁ δ₁) ε₁ δ₁}
    (ord : SignatureOrder P hθ E hE S e' z)
    (hpos : E.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P E hθ hE)
    (V : RestrictedModule (G)) (hm : V.IsMultiple (ABPTV.inCoordinates ρ Y))
    {x : Fin a ⊕ Fin b → ℝ} {y : FullIndex a b ε δ → ℝ}
    (hpair : IntegralProjectedPair S V x y) (mat : (R₁).MatchedOn x y)
    (laws : IntegralOrdinaryCorrespondence) (hint : IntegralOperators P hθ K E) :
    ∃ o ho, (retainedDatum hβ hdim (ν.signs o ho)).OrdinarySeries e X μ h23 α β ε₁ δ₁ := by
  have zα : tailWeight α (SectionFive.zeroLength_le α) = 0 := SectionFive.zero_tailWeight hα
  rw [zα] at hτ
  have shape := retainedDatum_shape hβ hdim ν
  obtain ⟨o,ho,p,T,q⟩ := laws hε hδ P hθ E hE K hp hr hc hpos hn ⟨t⟩ S e' z ord Y τ (R₁)
    _ hY hmin hτ hf shape V x y hm hpair mat
  obtain ⟨p₁,left,right⟩ := positioned_chamber P hθ E hE S ord hpos
  have rows := positioned_rows (R := (R₁).withParity o ho) P hθ E hE K hr hc S ord p T
  refine ⟨o,ho.trans ν.count,?_⟩
  exact series_from_initial (α := α) (β := β) (R := (R₁).withParity o ho) (f := z ((R₁).withParity o ho) p T)
    hf hp hc K hr E hα (retainedDatum_shape hβ hdim (ν.signs o (ho.trans ν.count)))
    h24 e' p₁ left right r cartan (ABPTV.inCoordinates ρ Y) hb F hn
    ((ABPTV.inCoordinates_simple ρ Y).mp hY)
    (fun U hU hu ↦ E.lowest_of_equal_highest K hc hn hτ hmin hU hu) hE t hε hδ hχ rows q hint

#print axioms series_from_parameter
end LineAxes
end OrthogonalAxes
end ClassicalFPP.OrdinaryGrading
