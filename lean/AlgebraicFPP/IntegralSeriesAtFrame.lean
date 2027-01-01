import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralOperatorFamily
import AlgebraicFPP.IntegralMatchedLabels
import AlgebraicFPP.IntegralOrderedFrames
import AlgebraicFPP.IntegralLowestTransport
import AlgebraicFPP.SpinSlopeOrder
import AlgebraicFPP.PositiveOrderRefinement
import AlgebraicFPP.PrincipalBasedFlags

/-! The ordinary Langlands datum at a single parameter in the integral orthogonal case. -/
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

include hf hr hp hc in
theorem series_from_initial [PreconnectedSpace K.K]
    (hα : Antitone α)
    (shape : R.HasShape (smallRow β (zeroLength α) ε₁ δ₁) (zeroLength α) ε₁ δ₁)
    (h24 : ABPTV.HermitianCriterionStatement.{0,0,0} P)
    (e' : Basis (Fin (zeroLength α) ⊕ Fin (retainedRank β (zeroLength α) ε₁ δ₁)) ℂ (Dual ℂ E.h))
    (p : Reselection E)
    (left : RowOrder p.t (fun i ↦ e' (.inl i)))
    (right : RowOrder p.t (fun i ↦ e' (.inr i)))
    (r : D₀.h →ₗ[ℂ] E.h)
    (cartan : TailCartan e e' (SectionFive.zeroLength_le α) (retained_le β (zeroLength α) ε₁ δ₁) r)
    (J₀ : Representations.{0} P.pairCoordinates)
    (hb : IntegralPlanes D₀ e)
    (F : RetainedPositions D₀ X μ (integralRows e α β) h23 E r
      (integralRows e' (tailWeight α (SectionFive.zeroLength_le α))
        (smallRow β (zeroLength α) ε₁ δ₁)) hr J₀)
    (hn : E.HasKillingNorm)
    (hs : J₀.IsIrreducible)
    (hl : ∀ U, E.IsHighestWeight U
        (integralRows e' 0 (smallRow β (zeroLength α) ε₁ δ₁)) → U.Occurs J₀.coaction →
        E.IsLowest J₀.coaction U)

    (hE : E.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)
    (t : SpinTorus E (Basis.ofEquivFun
      (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P E hθ hE)))
    (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hχ : ∃ C : PositiveCartan G, C.HasRealInfinitesimalCharacter J₀.action)
    (hor : RowRotation.Rows (R := R) P f E e' ε₁ δ₁ K)
    (hinit : InitialQuotient P hθ R f J₀)
    (hint : IntegralOperators P hθ K E) :
    R.OrdinarySeries e X μ h23 α β ε₁ δ₁ := by
  obtain ⟨d⟩ := RowRotation.has_actions P hθ (R := R) f hp hc
  obtain ⟨⟨large⟩,⟨small⟩⟩ := hor d
  obtain ⟨M⟩ := line_axes P hθ (c := R.c) (d := R.d) f hp hc
  obtain ⟨y,hy,hi,ho⟩ := SectionFour.exists_positive_order_refinement R.exponents
  let u := initial hy hi
  let W := M.blocks hf
  letI := splitLeviPresentation P (W.F.H u.val) K hr (W.F.real _)
  obtain ⟨D,hF,hD,_⟩ := W.F.based_chambers u W.nz W.perpendicular K hr
  obtain ⟨Z,hZ,hfin,hd,h₀⟩ := hinit M hf d u hy hi ho D (hF u) (hD u)
  have H := hint f M hf d u hy hi ho D hF hD Z hZ hfin hd
  obtain ⟨_,_,_,⟨T⟩,A₁,htr⟩ := hd
  exact M.series_of_discrete_tensor (R := R) (α := α) (β := β) (ε₁ := ε₁) (δ₁ := δ₁)
    hf d hp hc K hr u D Z E (hF u) (hD u) hfin hy hi ho hα shape h24 hZ H e' p left right
    large small r cartan J₀ hb F hn hs h₀ hl hE t hε hδ T A₁ htr hχ

#print axioms series_from_initial
end LineAxes
end OrthogonalAxes
end ClassicalFPP.OrdinaryGrading
