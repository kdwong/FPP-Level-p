import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCutAngular
import AlgebraicFPP.OrientedVectorRule
import AlgebraicFPP.PlaneActualFrame

/-! Existence of the prescribed raised compact type in the retained group. -/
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

theorem Selected.tail_free (u : Selected C x h j) : RaiseFree (tailWeight α C.size) j := by
  intro i hi
  apply u.free
  change s - rank α β + i.val < s - rank α β + j.val
  exact Nat.add_lt_add_left hi _

include hpos hc in
theorem Cut.raised_occurs
    (u : Selected C x h j) (hμ : D.IsHighestWeight μ (C.initial (o.basis (E₀).dualBasis))) :
    ∃ τ, D.IsHighestWeight τ (C.raised (o.basis (E₀).dualBasis) j) ∧ D.IsNeighbor μ τ := by
  have hr : SpinVectorRule (o.basis (E₀).dualBasis) 0 1 :=
    signed_spinVectorRule P hθ D hD o (by decide) (by decide) hpos ρ.separates hc
  have ha : Antitone (tailWeight α C.size) := SectionFive.tailWeight_antitone C.even _
  exact hr (tailWeight α C.size) 0 μ ha (fun _ _ _ ↦ le_rfl) hμ _ _
    (raise_neighbor (Selected.tail_free C u) ha) (.inr ⟨rfl,rfl⟩)

include hpos hc D₀ in
theorem Cut.raised_trial (G : PlaneCoordinates D (E₀))
    (M : MixedFrame C.fit (E₀) o (pairedRows C.fit o) (Q₀)) (hm : M.F.L = (d₀))
    (u : Selected C x h j) (hμ : D.IsHighestWeight μ (C.initial (o.basis (E₀).dualBasis))) :
    ∃ τ, D.IsHighestWeight τ (C.raised (o.basis (E₀).dualBasis) j) ∧ D.IsNeighbor μ τ ∧
      ∃ T : Trial M.F (pairedRows C.fit o) τ.action C.degree j Complex.I,
        Fintype.card T.I + 1 = 2*zeroLength β+2 := by
  obtain ⟨τ,hτ,hn⟩ := C.raised_occurs P hθ D hD hpos hc o u hμ
  exact ⟨τ,hτ,hn,C.raised_angular_type P hθ D hD o D₀ G j hτ M hm⟩

#print axioms Cut.raised_trial
end ClassicalFPP.SectionSeven
