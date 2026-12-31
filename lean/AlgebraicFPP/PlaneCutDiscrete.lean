import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCutNeighbor
import AlgebraicFPP.PlaneVisibleInduction
import AlgebraicFPP.PlaneShortVisibility
import AlgebraicFPP.PlaneSignatureFamily
import AlgebraicFPP.OrientedVectorRule
import AlgebraicFPP.PlaneActualFrame

/-! Ordinary induction of discrete plane coefficients in the mixed signature. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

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


include hpos hc in
theorem Cut.ordinary_from_discrete (T : SpinTorus D (E₀)) (hn : D.HasKillingNorm)
    (hr : P.AdjointDefinedOverReal) (sel : Selected C x h j)
    (hμ : D.IsHighestWeight μ (C.initial (o.basis (E₀).dualBasis)))
    (disc : ∀ M : MixedFrame C.fit (E₀) o (pairedRows C.fit o) (Q₀), M.F.L = (d₀) →
      MixedFrame.DiscreteInputs C M (x := x) (h := h) Y μ) :
    PlaneInductionInputs C P hθ D hD K o Y x h j μ := by
  intro M hm
  let : Nontrivial (ℂ ⊗[ℝ] (g₀)) := ⟨⟨M.F.axis j,0,M.nz j⟩⟩
  obtain ⟨_,Q,_,⟨D'⟩⟩ := D.fundamental_bottom hn hc hr
  let : Q.ambientPair.Presentation := ABPTV.leviGroupPresentation Q D'.levi_isLinearlyReductive
  obtain ⟨_,G,_⟩ := mixed_cartan P hθ D hD D' hpos hc T j
  obtain ⟨τ,hτ,neighbor,trial⟩ := C.raised_trial P hθ D hD hpos hc o D' G M hm sel hμ
  intro a b horder
  exact MixedFrame.from_discrete K C M D' Y hμ hτ neighbor trial
    (fun a ↦ moving_root_visible C.fit o P hθ D hD D' G M hm a (moving C.degree x h) j)
    (fun {_ _} ordr ↦ disc M hm ordr) horder

#print axioms Cut.ordinary_from_discrete
end ClassicalFPP.SectionSeven
