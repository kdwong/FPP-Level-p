import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralTerminalSymmetry
import AlgebraicFPP.IntegralFlagProjection
import AlgebraicFPP.IntegralFlagMissingShort
import AlgebraicFPP.IntegralFlagChamberSeries
import AlgebraicFPP.OrientedWeightFamily

/-! The ordinary series in Section 6 from a single initial inducing functional. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 640000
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

variable (M : LineAxes P hθ f) (hf : 0 < R.f)

open IntegralDatum RowRotation BlockAxes WithConv
variable {P hθ f}
namespace LineAxes

variable (d : Actions P f)
    (hp : HasSignatureAction P)
    (hc : ∀ z : ℂ ⊗[ℝ] A, z*z=z → z=0 ∨ z=1)
    (K : ABPTV.CompactRealization A) (hr : P.AdjointDefinedOverReal)
    (u : Grade R.blockNumber)

open OrdinaryInduction SectionFour
local notation "H₀" => (M.blocks hf).F.H u.val
local notation "π₀" => rationalStabilizerRestriction P.adjoint (H₀)
local notation "ν" => R.parameterAt R.scalarCoordinates R.x
variable [pr : (splitLevi P ((M.blocks hf).F.H u.val)).Presentation]
    (D : PlaneFlags P (splitLevi P ((M.blocks hf).F.H u.val)) (Fin R.blockNumber → ℂ) R.blockNumber)
    (Z : Representations.{0} (splitLevi P ((M.blocks hf).F.H u.val)))
    (E : CompactWeightData P)
open Langlands.HarishChandra PlaneFlags Module
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
local notation "N" => D.flag u
local notation "S" => D.split u
local notation "B" => M.blocks hf
local notation "rad" => (N).parabolicData.parabolic
variable {m n ε₁ δ₁ : ℕ} {α : SectionSix.Weight m} {β : Weight n}
  {A₀ g₂ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₂] [LieAlgebra ℝ g₂]
  [FiniteDimensional ℝ g₂] [IsSemisimple ℝ g₂] [IsKilling ℂ (ℂ ⊗[ℝ] g₂)]
  {P₀ : CartanPair A₀ g₂} [ρP₀ : P₀.pairCoordinates.Presentation] {D₀ : CompactWeightData P₀} {X : HC.{0} ρP₀.pair}
  {e : Basis (Fin m ⊕ Fin n) ℂ (Dual ℂ D₀.h)} {μ : CompactType A₀}
  {h23 : ABPTV.Theorem23Statement P₀}


include hr hp hc in
/-- The initial extremal functional and the block action suffice for every
admissible direction, including the terminal zero in even split signature. -/
theorem series_of_ordinary_coefficient [PreconnectedSpace K.K]
    (hF : IsFlag P (π₀) (H₀) (D.flag u))
    (hD : ∀ X, (D.split u).projection X = ((B).dual u).coordinates X.val)
    (hfin : FiniteTypeMultiplicities Z.coaction)
    (hy : ∀ i, 0 < u.val i) (hi : Function.Injective u.val)
    (ho : ∀ i j, R.exponents i < R.exponents j → u.val i < u.val j)
    (hα : Antitone α)
    (shape : R.HasShape (smallRow β (zeroLength α) ε₁ δ₁) (zeroLength α) ε₁ δ₁)
    (h24 : ABPTV.HermitianCriterionStatement.{0,0,0} P)
    (hZ : Z.IsIrreducible)
    (Y : InducingAxes N Z (pointRepresentation d.small) hr)
    (H : (B).Factors u K D Z E (d.first K) (d.second K))
    (e' : Basis (Fin (zeroLength α) ⊕ Fin (retainedRank β (zeroLength α) ε₁ δ₁)) ℂ (Dual ℂ E.h))
    (p : Reselection E)
    (left : RowOrder p.t (fun i ↦ e' (.inl i)))
    (right : RowOrder p.t (fun i ↦ e' (.inr i)))
    (large : LargeRowAxes e' (d.firstAction K) (d.second K) ε₁)
    (small : SmallRowAxes e' (d.first K) (d.secondAction K) δ₁)
    (r : D₀.h →ₗ[ℂ] E.h)
    (cartan : TailCartan e e' (SectionFive.zeroLength_le α) (retained_le β (zeroLength α) ε₁ δ₁) r)
    (J₀ : Representations.{0} P.pairCoordinates)
    (hb : IntegralPlanes D₀ e)
    (F : RetainedPositions D₀ X μ (integralRows e α β) h23 E r
      (integralRows e' (tailWeight α (SectionFive.zeroLength_le α))
        (smallRow β (zeroLength α) ε₁ δ₁)) hr J₀)
    (hn : E.HasKillingNorm)
    (hs : J₀.IsIrreducible)
    (h₀ : ProjectsOnto
      (D.series Z (ν) u) J₀)
    (hl : ∀ U, E.IsHighestWeight U
        (integralRows e' 0 (smallRow β (zeroLength α) ε₁ δ₁)) → U.Occurs J₀.coaction →
        E.IsLowest J₀.coaction U)
    (hcoef : M.PlaneCoefficient hf d u Z)
    (C : PositiveCartan G) (hh : C.h ≤ rad)
    (hn' : positiveRootSubalgebra C.h C.positiveElement ≤ rad)
    (ht : ∀ i, (B).F.axis (R.slot (.inl i)) ∈ C.h)
    (η : Dual ℂ C.h) (φ : Dual ℂ Z.V) (hφ : φ ≠ 0)
    (he : ∀ x : C.h, ∀ v,
      φ (Z.action ((N).parabolicData.projection (LieSubalgebra.inclusion hh x)) v) = η x * φ v)
    (hz : ∀ x : positiveRootSubalgebra C.h C.positiveElement, ∀ v,
      φ (Z.action ((N).parabolicData.projection (LieSubalgebra.inclusion hn' x)) v) = 0)
    (hχ : C.HasRealInfinitesimalCharacter J₀.action) :
    R.OrdinarySeries e X μ h23 α β ε₁ δ₁ := by
  let T := (B).lineAxes N S u hD
  let Y₀ := d.defining hθ K T.vector
    (fun i ↦ ((B).vector N S u hD i).trans (M.blocks_line P hθ f hf i)) hc
  have ht' : ∀ i, T.vector i ∈ C.h := fun i ↦ by
    rw [show T.vector i = _ from (B).vector N S u hD i]
    exact ht i
  obtain ⟨hw⟩ := weights_of_initial_functional N Z S R.scalarCoordinates K T Y₀ hZ
    hF.surjective (D.span u) C hh hn' ht' η φ hφ he hz hs hχ h₀.subquotient
  exact (B).on_chamber (α := α) (β := β) (e := e) (X := X) (h23 := h23)
    (μ := μ) (ε := ε₁) (δ := δ₁) u K hr D Z E hF hD hfin
    (fun hd _ _ ha _ _ hw' hq θ ↦ M.blocks_missing_short hf hd ha hw' hq θ)
    hy hi ho hα shape h24 hZ Y₀ Y H e' (d.firstAction K) (d.secondAction K) rfl
    p left right large small r cartan J₀ hb F hn hs h₀ hl (fun I _ ↦ hw I)
    (M.frame_symmetry hf d hp hc K hr u N S Z hF hD hy ho hcoef)

#print axioms series_of_ordinary_coefficient
end LineAxes
end OrthogonalAxes
end ClassicalFPP.OrdinaryGrading
