import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneStartAtProjection
import AlgebraicFPP.PlaneResidualData

/-! The four classical inputs for induction from discrete planes. -/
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
attribute [local irreducible] SectionFour.RelativeNormalizedInductionData.rightInductionFunctor
open SectionSix
open OrdinaryGrading OrthogonalAxes OrthogonalReflection
attribute [local instance 100] LieRing.ofAssociativeRing

open CategoryTheory Langlands.HarishChandra

def MixedHermitianCriterion : Prop :=
  ∀ {r b : ℕ}
  {A : Type} [CommRing A] [HopfAlgebra ℝ A] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b)))]
  (P : CartanPair A (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b)))
  [ρ : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin 0) (Fin r) (Fin 1) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin 0) (Fin r) (Fin 1) (Fin b) P)
  (hpos : D.positiveElement = signatureChosenPositiveElement (Fin 0) (Fin 1) P D hθ hD)
  (hc : ∀ t : ℂ ⊗[ℝ] A, t*t=t → t=0 ∨ t=1) (hp : HasSignatureAction P)
  (K : ABPTV.CompactRealization A)
  [PreconnectedSpace K.K]
  (_hr : P.AdjointDefinedOverReal), ABPTV.HermitianCriterionStatement.{0,0,0} P

structure PlaneInductionTheorems : Prop where
  hermitian : MixedHermitianCriterion
  parameter : OrdinaryPlaneCorrespondence
  linear : OrdinaryGrading.OrthogonalPlanes.FullLinearSeries
  integrals : AssociatedPlaneIntegrals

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



variable (laws : PlaneInductionTheorems)

include hpos hc hp laws in
theorem signature_from_projection (T : SpinTorus D (E₀)) (hn : D.HasKillingNorm)
    (pr : Parameters C v x) (gap : Exceptional (contents α β 0 1) v h) (hj : Selected C x h j)
    (hr : P.AdjointDefinedOverReal)
    (hμ : D.IsHighestWeight μ (C.initial (o.basis (E₀).dualBasis)))
    (hy : Simple Y) (ho : μ.Occurs (ABPTV.inCoordinates ρ Y).coaction)
    (hχ : ∃ J : PositiveCartan (ℂ ⊗[ℝ] (g₀)), J.HasRealInfinitesimalCharacter
      (ABPTV.inCoordinates ρ Y).action)
    (U : RestrictedModule (ℂ ⊗[ℝ] (g₀))) (hm : U.IsMultiple (ABPTV.inCoordinates ρ Y))
    (w : Fin (rank α β) ⊕ Fin (zeroLength β) → ℝ)
    (pair : ProjectedPair o U C.tailCentre w) (hw : C.Realizes x w) :
    ∃ (τ : CompactType A) (_ : D.IsHighestWeight τ (C.raised (o.basis (E₀).dualBasis) j))
      (S : Ray → Representations.{0} P.pairCoordinates)
      (J : Ray → HC.{0} ρ.pair)
      (_ : PlaneFamily C x h j P K.complexPoints S (fun u ↦ ABPTV.inCoordinates ρ (J u)) μ τ),
      J origin = Y := by

  have hg := (mixed_residual_data C P hθ D hD hpos hc o Y T j hn hr hμ hy ho).2
  have hs := C.start_at_projection P hθ D hD hpos hc hp K o Y T hn hr hy hg U hm w pair hw laws.parameter
  have hi := C.ordinary_from_start P hθ D hD hpos hc hp K o Y T hn hr hj hμ ho
    (fun i ↦ (C.degrees i).1) (pr.planes gap) laws.linear laws.integrals hs
  have herm := laws.hermitian P hθ D hD hpos hc hp K hr
  exact mixed_signature_family C P hθ D hD hpos hc hp K o Y T hn pr gap hj hr herm hμ hy ho hχ hi

#print axioms signature_from_projection
end ClassicalFPP.SectionSeven
