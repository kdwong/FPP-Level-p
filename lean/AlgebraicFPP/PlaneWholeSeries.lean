import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSignatureFamily
import AlgebraicFPP.PlaneEntireCut
import AlgebraicFPP.FundamentalBorel
import AlgebraicFPP.OrthogonalDescent

/-! A whole group with the retained mixed signature. -/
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
variable {r u s t : ℕ} {α : Weight s} {β : Weight t} (C : Cut α β)
  {A : Type} [CommRing A] [HopfAlgebra ℝ A] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin u))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin u))]
  [IsKilling ℂ (ℂ ⊗[ℝ] (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin u)))]
  (P : CartanPair A (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin u)))
  [ρ : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin 0) (Fin r) (Fin 1) (Fin u))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin 0) (Fin r) (Fin 1) (Fin u) P)
  (hpos : D.positiveElement = signatureChosenPositiveElement (Fin 0) (Fin 1) P D hθ hD)
  (hc : ∀ t : ℂ ⊗[ℝ] A, t*t=t → t=0 ∨ t=1) (hp : HasSignatureAction P)
  (K : ABPTV.CompactRealization A)
  [PreconnectedSpace K.K]
  (o : PlaneSigns r u 0 1)
  {v : FullIndex s t 0 1 → ℝ} {x : Fin (rank α β) → ℝ} {h : ℝ} {j : Fin (rank α β)}
  (Y : HC.{0} ρ.pair) {μ : CompactType A}

local notation "E₀" => Basis.ofEquivFun (signatureChosenCompactCartanEquiv (Fin 0)
  (Fin r) (Fin 1) (Fin u) P D hθ hD)
local notation "f" => o.basis (E₀).dualBasis
local notation "g₀" => SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin u)

def WholePlaneInputs (er : r = rank α β) (eu : u = zeroLength β)
    (x : Fin (rank α β) → ℝ) (h : ℝ) (j : Fin (rank α β)) (μ : CompactType A) : Prop := by
  clear hpos hc hp
  subst r u
  exact PlaneInductionInputs C P hθ D hD K o Y x h j μ

include hpos hc hp in
theorem whole_plane_series
    (e : Basis (Fin s ⊕ Fin t) ℂ (Dual ℂ D.h))
    (h23 : ABPTV.Theorem23Statement P)
    (T : SpinTorus D (E₀)) (hn : D.HasKillingNorm)
    (pr : Parameters C v x) (gap : Exceptional (contents α β 0 1) v h) (hj : Selected C x h j)
    (hr : P.AdjointDefinedOverReal)
    (h24 : ABPTV.HermitianCriterionStatement.{0,0,0} P)
    (hμ : D.IsHighestWeight μ (spinRows e α β))
    (hy : Simple Y) (ho : μ.Occurs (ABPTV.inCoordinates ρ Y).coaction)
    (hχ : ∃ J : PositiveCartan (ℂ ⊗[ℝ] (g₀)), J.HasRealInfinitesimalCharacter
      (ABPTV.inCoordinates ρ Y).action)
    (hfull : ¬ C.Proper)
    (er : r = rank α β) (eu : u = zeroLength β)
    (π : TailProjection e (f) LinearMap.id (er.le.trans C.size)
      (eu.le.trans (SectionFive.zeroLength_le β)))
    (src : WholePlaneInputs C P hθ D hD K o Y er eu x h j μ) :
    PlaneSeries e Y μ h23 C x h j := by
  subst r u
  letI : MeasurableSpace K.K := borel _
  letI : BorelSpace K.K := ⟨rfl⟩
  have hb := C.initial_whole π hfull
  rw [← hb] at hμ
  obtain ⟨τ,hτ,S,J,F,hJ⟩ :=
    mixed_signature_family C P hθ D hD hpos hc hp K o Y T hn pr gap hj hr h24 hμ hy ho hχ src
  exact PlaneFamily.whole_series F hJ h23 π hb hτ

#print axioms whole_plane_series
end ClassicalFPP.SectionSeven
