import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneActualDeformation
import AlgebraicFPP.FundamentalBorel
import AlgebraicFPP.OrthogonalDescent

/-! The mixed-parity ray on the given spin group, including its base point. -/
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

/-- The discrete series and the ordinary integral identities for the signed planes.
All angular and split coordinates refer to the specified matrix action. -/
def PlaneInductionInputs (x : Fin (rank α β) → ℝ) (h : ℝ) (j : Fin (rank α β)) (μ : CompactType A) : Prop :=
  ∀ M : MixedFrame C.fit (E₀) o (pairedRows C.fit o) (Q₀), M.F.L = (d₀) →
    MixedFrame.OrdinaryInputs K C M (x := x) (h := h) Y μ j

include hpos hc hp in
theorem mixed_signature_family (T : SpinTorus D (E₀)) (hn : D.HasKillingNorm)
    (pr : Parameters C v x) (gap : Exceptional (contents α β 0 1) v h) (hj : Selected C x h j)
    (hr : P.AdjointDefinedOverReal)
    (h24 : ABPTV.HermitianCriterionStatement.{0,0,0} P)
    (hμ : D.IsHighestWeight μ (C.initial (o.basis (E₀).dualBasis)))
    (hy : Simple Y) (ho : μ.Occurs (ABPTV.inCoordinates ρ Y).coaction)
    (hχ : ∃ J : PositiveCartan (ℂ ⊗[ℝ] (g₀)), J.HasRealInfinitesimalCharacter
      (ABPTV.inCoordinates ρ Y).action)
    (ind : PlaneInductionInputs C P hθ D hD K o Y x h j μ) :
    ∃ (τ : CompactType A) (_ : D.IsHighestWeight τ (C.raised (o.basis (E₀).dualBasis) j))
      (S : Ray → Representations.{0} P.pairCoordinates)
      (J : Ray → HC.{0} ρ.pair)
      (_ : PlaneFamily C x h j P K.complexPoints S (fun u ↦ ABPTV.inCoordinates ρ (J u)) μ τ),
      J origin = Y := by
  obtain ⟨M,hm⟩ := mixed_frame C.fit o P hθ D hD hp hc hr
  let : Nontrivial (ℂ ⊗[ℝ] (g₀)) := ⟨⟨M.F.axis j,0,M.nz j⟩⟩
  obtain ⟨_,Q,_,⟨D₀⟩⟩ := D.fundamental_bottom hn hc hr
  let : Q.ambientPair.Presentation := ABPTV.leviGroupPresentation Q D₀.levi_isLinearlyReductive
  obtain ⟨inner,c,z⟩ := mixed_cartan P hθ D hD D₀ hpos hc T j
  exact MixedFrame.deformation K C M D₀ T Y pr gap hj hr h24 inner c z hμ
    (mixed_card C.fit) hy ho hχ (ind M hm)

#print axioms mixed_signature_family
end ClassicalFPP.SectionSeven
