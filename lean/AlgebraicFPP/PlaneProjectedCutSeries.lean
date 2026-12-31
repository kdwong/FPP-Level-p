import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCutParabolic
import AlgebraicFPP.PlaneProjectedTailSeries
import AlgebraicFPP.SelectedRealParameter

/-! The normalized inducing parameter on the cut of Lemma 7.3. -/
set_option Elab.async false
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 340000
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


local notation "φ" => signaturePairedComplexificationEquiv (Fin 0) (Fin a) (Fin 1) (Fin b)

local notation "coords" => signatureChosenCompactCartanEquiv (Fin 0) (Fin a) (Fin 1) (Fin b) P D hθ hD

open SectionSeven
variable {α : Weight a} {β : Weight b} (R : Cut α β)
local notation "l₀" => SignatureRealLieAlgebra (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β))
local notation "J₀" => OrthogonalCompactIndex (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β))
open CategoryTheory Langlands.LinearAlgebraicGroups SectionFour
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (s : PlaneSigns a b 0 1) {X : HC.{0} ρP.pair} {μ : CompactType A₀}
  (h23 : ABPTV.Theorem23Statement P) (I : ABPTV.BottomLayerInput C X)
  {v : FullIndex a b 0 1 → ℝ} {x : Fin (rank α β) → ℝ} {h : ℝ} {j : Fin (rank α β)}
local notation "ec" => s.basis (basis₀)

local notation "c₀" => signatureOriginalFullCartanDualBasis (Fin 0) (Fin a) (Fin 1) (Fin b)
  P hθ D Q C hD

theorem projected_series_at_cut
    (K : ABPTV.CompactRealization A₀) (hp : HasSignatureAction P)
    (T : SpinTorus D (Basis.ofEquivFun (coords)))
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin 0) (Fin 1) P D hθ hD)
    (hμ : I.lowestType = μ) (hw : I.weight = spinRows (ec) α β)
    (hg : ∀ i, ((ec) i C.compactGrading).re = SectionSeven.contents α β 0 1 (.inl i))
    {L : PositiveCartan (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))}
    (Λ : L.DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (ha : I.lambdaA = realCoordinateWeightMap (ec)
      (fun i ↦ SectionSeven.contents α β 0 1 (.inl i)))
    (pr : Parameters R (fun i ↦ ((s.fullBasis (c₀)).repr (C.fineParameter I h23) i).re) x)
    (gap : Exceptional (SectionSeven.contents α β 0 1)
      (fun i ↦ ((s.fullBasis (c₀)).repr (C.fineParameter I h23) i).re) h)
    (hj : Selected R x h j) (w : R.Proper)
    (laws : PlaneInductionTheorems) :
    PlaneSeries (ec) X μ h23 R x h j := by
  obtain ⟨y,hy,hny,hc,hx,hy'⟩ :=
    signature_cut_parabolic P hθ D Q C hD s I R gap.positive w hg
  let U := C.projectedParameterParabolic y hy hny
  let V := C.atWeight y hy hny
  let J := C.onGrading y hy hny I hc
  let ev : Dual ℂ Q.C.h → (FullIndex a b 0 1 → ℝ) :=
    fun z i ↦ ((s.fullBasis (c₀)).repr z i).re
  have he := congrArg ev (C.fineParameter_onGrading I h23 y hy hny hc)
  have pp := (congrArg (fun m ↦ Parameters R m x) he).mpr pr
  have gg := (congrArg (fun m ↦ Exceptional (SectionSeven.contents α β 0 1) m h) he).mpr gap
  have hnz : 2 < Fintype.card (J₀) := by
    have := mixed_card R.fit
    have := j.isLt
    omega
  let : Nonempty (J₀) := Fintype.card_pos_iff.mp (by omega)
  let : FiniteDimensional ℝ (l₀) :=
    Module.Finite.of_injective (l₀).incl.toLinearMap (fun _ _ h ↦ Subtype.ext h)
  let : IsKilling ℝ (l₀) :=
    signature_killing_of_card (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β)) hnz
  let : IsKilling ℂ (ℂ ⊗[ℝ] l₀) := isKilling_complexification
  have hr := (V.selectedAtFineParameter J h23).parameter_real
    ((ABPTV.inCoordinates_simple ρP X).mpr I.irreducible) Λ hχ
  exact projected_plane_series P hθ D U V hD R s h23 J K hp T hpos hμ hw hx hy' hr ha pp gg hj laws

#print axioms projected_series_at_cut
end ClassicalFPP.SectionSix
