import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneNormalizedProjection
import AlgebraicFPP.PlaneProjectedCutSeries
import AlgebraicFPP.PlaneProjectedWholeSeries

/-! The retained rows for a fixed grading of the projection. -/
set_option Elab.async false
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 442000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
attribute [local irreducible] SectionFour.RelativeNormalizedInductionData.rightInductionFunctor
open CompactFactor
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b : ℕ}
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin 0) (Fin a) (Fin 1) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin 0) (Fin a) (Fin 1) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin 0) (Fin a) (Fin 1) (Fin b)
  P D hθ hD
local notation "coords" => signatureChosenCompactCartanEquiv (Fin 0) (Fin a) (Fin 1) (Fin b)
  P D hθ hD
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b)

variable (s : PlaneSigns a b 0 1)
local notation "e₀" => s.basis (basis₀)

local notation "Ix" => Fin a ⊕ Fin b
open SectionFour SectionSeven CategoryTheory
variable {α : Weight a} {β : Weight b} {X : HC.{0} ρP.pair}
  {μ : CompactType A₀} {h23 : ABPTV.Theorem23Statement P} {ψ : Dual ℂ Q.C.h}
local notation "ct" => fun i : Fin a ⊕ Fin b ↦ SectionSeven.contents α β 0 1 (.inl i)


variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (K : ABPTV.CompactRealization A₀) [PreconnectedSpace K.K]
  (R : Cut α β)
  {v : FullIndex a b 0 1 → ℝ} {x : Fin (rank α β) → ℝ} {h : ℝ} {j : Fin (rank α β)}

local notation "c₀" => signatureOriginalFullCartanDualBasis (Fin 0) (Fin a) (Fin 1) (Fin b)
  P hθ D Q C hD
include K in
theorem series_at_grading
    (hp : HasSignatureAction P) (hN : D.HasKillingNorm)
    (T : SpinTorus D (Basis.ofEquivFun (coords)))
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin 0) (Fin 1) P D hθ hD)
    (hX : Simple X) (ho : μ.Occurs (ABPTV.inCoordinates ρP X).coaction)
    (hμ : D.IsHighestWeight μ (spinRows (e₀) α β))
    {L : PositiveCartan (𝔤)} (Λ : L.DominantRealParameter)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (I : ABPTV.BottomLayerInput C X)
    (ht : I.lowestType = μ) (hw : I.weight = spinRows (e₀) α β)
    (ha : I.lambdaA = realCoordinateWeightMap (e₀) (ct))
    (hg : ∀ i, ((e₀) i C.compactGrading).re = (ct) i)
    (pr : Parameters R (fun i ↦ ((s.fullBasis (c₀)).repr (C.fineParameter I h23) i).re) x) (gap : Exceptional (SectionSeven.contents α β 0 1) (fun i ↦ ((s.fullBasis (c₀)).repr (C.fineParameter I h23) i).re) h)
    (hj : Selected R x h j)
    (laws : PlaneInductionTheorems) :
    PlaneSeries (e₀) X μ h23 R x h j := by
  by_cases full : R.Proper
  · exact projected_series_at_cut P hθ D Q C hD R s h23 I K hp T hpos ht hw hg Λ hχ ha pr gap hj full laws
  · have er := (R.entire full).1.symm
    have eu := (R.entire full).2.symm
    have hr := (C.selectedAtFineParameter I h23).parameter_real hX Λ hχ
    have hr' : C.fineParameter I h23 ∈ Q.C.rootSystem.rootSpan ℝ := by
      rw [← C.selected_parameter_shift I h23]
      exact (Q.C.rootSystem.rootSpan ℝ).add_mem hr Q.rhoU_mem_real
    have pair := ProjectedPair.whole P hθ D Q C hD I h23 s (ct) ha hr'
    have idt (i : Fin a ⊕ Fin b) :
        tailSlots (er.le.trans R.size) (eu.le.trans (SectionFive.zeroLength_le β)) i = i := by
      cases i with
      | inl j => exact congrArg Sum.inl (tail_self j)
      | inr j => exact congrArg Sum.inr (tail_self j)
    let u : Fin a ⊕ Fin b → ℝ := (ct)
    let w : Fin a ⊕ Fin b → ℝ := fun i ↦ ((s.fullBasis (c₀)).repr (C.fineParameter I h23) (.inl i)).re
    exact projected_whole_series R P hθ D hD hpos C.ambientConnected hp K s X (e₀) h23 T hN
      pr gap hj C.realAdjoint hμ hX ho ⟨L,Λ,hχ⟩ full er eu (TailProjection.self (e₀))
      u w (fun i ↦ congrArg u (idt i).symm) (fun i ↦ congrArg w (idt i).symm) pair laws

#print axioms series_at_grading
end ClassicalFPP.SectionSix
