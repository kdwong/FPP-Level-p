import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralTerminalSymmetry
import AlgebraicFPP.IntegralFlagProjection
import AlgebraicFPP.IntegralFlagMissingShort
import AlgebraicFPP.IntegralFlagChamberSeries
import AlgebraicFPP.OrientedWeightFamily
import AlgebraicFPP.IntegralTerminalSeries
import AlgebraicFPP.IntegralGradingBlocks

/-! Application of the discrete series calculation to every admissible deformation of Proposition 6.4. -/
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



local notation "B₀" => rationalStabilizerCoordinate P.adjoint (H₀)
local notation "ι" => fun q : B₀ →ₐ[ℂ] ℂ ↦ toConv (q.comp (π₀).toAlgHom)
open RealPlane Langlands.LinearAlgebraicGroups
variable {plane : Fin R.r → (SRV.elementCentralizer ((M.blocks hf).F.H u.val)) →ₗ⁅ℂ⁆ planeLie}
  {compact : Fin R.r → planeOrthogonalCoordinateAlgebra →ₐc[ℂ]
      rationalStabilizerCoordinate P.adjoint ((M.blocks hf).F.H u.val)}
  {chi : GroupLike ℂ (rationalStabilizerCoordinate P.adjoint ((M.blocks hf).F.H u.val))}
local notation "c₀" => fun p : B₀ →ₐ[ℂ] ℂ ↦ pointRepresentation d.small ((ι) p)


include hr hp hc in
/-- Once the ordinary quotient has been identified, every admissible
motion is determined by the untwisted tensor product and its compact
blocks. In particular no choice of an inducing functional or auxiliary
positive system occurs among the hypotheses. -/
theorem series_of_discrete_tensor [PreconnectedSpace K.K]
    (hF : IsFlag P (π₀) (H₀) (D.flag u))
    (hD : ∀ X, (D.split u).projection X = ((B).dual u).coordinates X.val)
    (hfin : FiniteTypeMultiplicities Z.coaction)
    (hy : ∀ i, 0 < u.val i) (hi : Function.Injective u.val)
    (ho : ∀ i j, R.exponents i < R.exponents j → u.val i < u.val j)
    (hα : Antitone α)
    (shape : R.HasShape (smallRow β (zeroLength α) ε₁ δ₁) (zeroLength α) ε₁ δ₁)
    (h24 : ABPTV.HermitianCriterionStatement.{0,0,0} P)
    (hZ : Z.IsIrreducible)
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

    (hE : E.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)
    (t : SpinTorus E (Basis.ofEquivFun
      (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P E hθ hE)))
    (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (T : DiscretePlaneTensorRealization Z R.l plane compact chi)
    (A₁ : R.CompactBlocks (c₀) compact chi)
    (htr : ∀ i X, plane i X = planeTracelessProjection (graphBlock f X.val i))
    (hχ : ∃ C : PositiveCartan G, C.HasRealInfinitesimalCharacter J₀.action) :
    R.OrdinarySeries e X μ h23 α β ε₁ δ₁ := by
  obtain ⟨y,hy',hK⟩ := M.central_grading hf hr u
  obtain ⟨C,hh,hn',ht,η,φ,hφ,he,hz⟩ :=
    (B).F.evaluation_of_discrete_tensor u (N) Z hF T y hy'
      (fun i ↦ (htr i _).trans (M.grading_block hf u i))
      (fun i ↦ (htr i y).trans (hK i))
  obtain ⟨C',Λ,hΛ⟩ := hχ
  obtain ⟨i⟩ := C'.chamber_conjugacy C
  obtain ⟨Y⟩ := M.axes_of_tensor hf d hc K hr u (N) Z hF E hE t hε hδ T A₁
  exact M.series_of_ordinary_coefficient (α := α) (β := β) (ε₁ := ε₁) (δ₁ := δ₁)
    hf d hp hc K hr u D Z E hF hD hfin hy hi ho hα shape h24 hZ Y H e' p left right
    large small r cartan J₀ hb F hn hs h₀ hl (M.coefficient_of_tensor hf d u Z T A₁ htr)
    C hh hn' (fun j ↦ ht _) η φ hφ he hz ⟨i.parameter Λ, by rw [i.character]; exact hΛ⟩

#print axioms series_of_discrete_tensor
end LineAxes
end OrthogonalAxes
end ClassicalFPP.OrdinaryGrading
