import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneAssociatedFacts
import AlgebraicFPP.PlaneOrdinaryStart

/-! Application of the ordinary standard module theorem to the discrete series at the origin. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

namespace ClassicalFPP.SectionSeven
open SectionSix
open OrdinaryGrading OrthogonalAxes OrthogonalReflection
attribute [local instance 100] LieRing.ofAssociativeRing

open CategoryTheory Langlands.HarishChandra
variable {s t : ℕ} {α : Weight s} {β : Weight t} (C : Cut α β)
  {A : Type} [CommRing A] [HopfAlgebra ℝ A] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β)))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β)))]
  [IsKilling ℂ (ℂ ⊗[ℝ] (SignatureRealLieAlgebra (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β))))]
  (P : CartanPair A (SignatureRealLieAlgebra (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β))))
  [ρ : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β)))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β)) P)
  (hpos : D.positiveElement = signatureChosenPositiveElement (Fin 0) (Fin 1) P D hθ hD)
  (hc : ∀ t : ℂ ⊗[ℝ] A, t*t=t → t=0 ∨ t=1) (hp : HasSignatureAction P)
  (K : ABPTV.CompactRealization A)
  [PreconnectedSpace K.K] [MeasurableSpace K.K] [BorelSpace K.K]
  (o : PlaneSigns (rank α β) (zeroLength β) 0 1)
  {v : FullIndex s t 0 1 → ℝ} {x : Fin (rank α β) → ℝ} {h : ℝ} {j : Fin (rank α β)}
  (Y : HC.{0} ρ.pair) {μ : CompactType A}

local notation "E₀" => Basis.ofEquivFun (signatureChosenCompactCartanEquiv (Fin 0)
  (Fin (rank α β)) (Fin 1) (Fin (zeroLength β)) P D hθ hD)
local notation "Q₀" => orthogonalSignatureMatrix (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β))
local notation "d₀" => signatureMatrices (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β))
local notation "g₀" => SignatureRealLieAlgebra (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β))


variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  (D₀ : BottomLayerCartan D Q)
open SplitMatrices


attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
open SignedOrder
def Cut.StartsInPlanes (x : Fin (rank α β) → ℝ) : Prop :=
  ∀ M : MixedFrame C.fit (E₀) o (pairedRows C.fit o) (Q₀), M.F.L = (d₀) →
  ∀ a : Grade (rank α β), ∀ [_pc : (splitLevi P (M.F.H a.val)).Presentation]
    (G : PlaneFlags P (splitLevi P (M.F.H a.val)) (Fin (rank α β) → ℂ) (rank α β)),
    (∀ d, IsFlag P (rationalStabilizerRestriction P.adjoint (M.F.H a.val))
      (M.F.H d.val) (G.flag d)) →
    (∀ d X, (G.split d).projection X = (M.F.dualAxes a M.nz M.perp).coordinates X.val) →
    M.OrdinaryStart G (ABPTV.inCoordinates ρ Y) C.degree x

include hpos hc hp in
theorem Cut.ordinary_from_start (T : SpinTorus D (E₀)) (hn : D.HasKillingNorm)
    (hr : P.AdjointDefinedOverReal) (sel : Selected C x h j)
    (hμ : D.IsHighestWeight μ (C.initial (o.basis (E₀).dualBasis)))
    (ho : μ.Occurs (ABPTV.inCoordinates ρ Y).coaction)
    (hl : ∀ i, 2 ≤ C.degree i)
    (pl : Planes (multiplicity α β) C.degree x h)
    (hg : OrdinaryGrading.OrthogonalPlanes.FullLinearSeries)
    (hks : AssociatedPlaneIntegrals)
    (data : C.StartsInPlanes P hθ D hD o Y x) :
    PlaneInductionInputs C P hθ D hD K o Y x h j μ := by
  refine C.ordinary_from_product P hθ D hD hpos hc K o Y T hn hr sel hμ ho hl pl hg ?_
  intro M hm a b _ pc pL G U rot hG hproj hrot
  let U₁ := data M hm a G hG hproj
  let Z := Classical.choose U₁
  have hZ := (Classical.choose_spec U₁).1
  have hd := (Classical.choose_spec U₁).2.1
  have hor := (Classical.choose_spec U₁).2.2
  have hf := hks C.fit P hθ D hD hpos hc hp K o hr hn T M hm a G rot hG hproj hrot C.degree hl Z hZ hd
  exact ⟨Z,hZ,hd,MixedFrame.at_origin M G Z (ABPTV.inCoordinates ρ Y) x (moving C.degree x h) hor,
    MixedFrame.integrals_of_factors C M G Z rot U hf⟩

#print axioms Cut.ordinary_from_start
end ClassicalFPP.SectionSeven
