import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneNormalizedContents
import AlgebraicFPP.PlaneIntermediateSeries
import AlgebraicFPP.PlaneWholeSeries

/-! The two cases of the cut on a fixed lowest compact type. -/
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2250000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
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

def MixedPlaneInputs (X : HC.{0} ρP.pair) (μ : CompactType A₀)
    (ψ : Dual ℂ Q.C.h) (x : Fin (rank α β) → ℝ) (h : ℝ) (j : Fin (rank α β)) : Prop :=
  if w : R.Proper then
    ∀ (y : C.Weight) (hy : C.Dominant (fun _ ↦ True) y) (hny : y ≠ 0),
      let U := C.projectedParameterParabolic y hy hny
      let T := C.atWeight y hy hny
      (∀ i, ((e₀) i T.compactGrading).re = (ct) i) →
      PlaneCutInputs P hθ D U T hD R s ψ x h j
  else
    ABPTV.HermitianCriterionStatement.{0,0,0} P ∧
    WholePlaneInputs R P hθ D hD K s X (R.entire w).1.symm (R.entire w).2.symm x h j μ

theorem series_of_mixed_inputs
    (hp : HasSignatureAction P) (hN : D.HasKillingNorm)
    (T : SpinTorus D (Basis.ofEquivFun (coords)))
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin 0) (Fin 1) P D hθ hD)
    (hX : Simple X) (ho : μ.Occurs (ABPTV.inCoordinates ρP X).coaction)
    (hμ : D.IsHighestWeight μ (spinRows (e₀) α β))
    (Λ : Q.C.DominantRealParameter)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (sel : C.SelectedAtProjection X h23 μ (spinRows (e₀) α β)
      (realCoordinateWeightMap (e₀) (ct)) ψ)
    (pr : Parameters R v x) (gap : Exceptional (SectionSeven.contents α β 0 1) v h)
    (hj : Selected R x h j)
    (src : MixedPlaneInputs P hθ D Q C hD s K R X μ ψ x h j) :
    PlaneSeries (e₀) X μ h23 R x h j := by
  unfold MixedPlaneInputs at src
  split at src
  next w =>
    obtain ⟨y,hy,hny,I,ht,hw,he,hg⟩ :=
      normalized_content_input P hθ D Q C hD s sel gap.positive (.inl (tailIndex R.size j))
    refine plane_series_at_cut P hθ D _ (C.atWeight y hy hny) hD R s h23 I K hp T hpos ht hw hg
      Λ hχ pr gap hj w ?_
    rw [he]
    exact src y hy hny hg
  next w =>
    exact whole_plane_series R P hθ D hD hpos C.ambientConnected hp K s X (e₀) h23 T hN
      pr gap hj C.realAdjoint src.1 hμ hX ho ⟨Q.C,Λ,hχ⟩ w (R.entire w).1.symm
      (R.entire w).2.symm (TailProjection.self (e₀)) src.2

#print axioms series_of_mixed_inputs
end ClassicalFPP.SectionSix
