import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalFrame
import AlgebraicFPP.PrincipalWholeSpectrum
import AlgebraicFPP.SpinFineImageSigns
import AlgebraicFPP.SpinProjectionSigns
import AlgebraicFPP.SignatureZeroImages
import AlgebraicFPP.SignatureWholeImages

/-! Genuine split principal images on the whole signature. -/

set_option Elab.async false
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "basis₁" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P hθ D Q C hD

open ClassicalFPP.SectionThree

local notation "B₀" => Basis.ofEquivFun
  (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (K : ABPTV.CompactRealization A₀) [PreconnectedSpace K.K]
  (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
  {X : HC.{0} ρP.pair} {μ : CompactType A₀}
  (hX : (ABPTV.inCoordinates ρP X).IsIrreducible) (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)

open SectionFour CompactFactor CategoryTheory

variable (s : PlaneSigns a b ε δ) {α : Weight a} {β : Weight b}
local notation "e₀" => s.basis (basis₀)
local notation "e₁" => s.fullBasis (basis₁)
local notation "T₀" => ABPTV.theorem23 P


open Axes
include hpos in
theorem principal_whole_order
    {c d : ℕ} {x : Fin c → ℝ} {I : Finset (Fin c)}
    (hp : HasSignatureAction P) (hN : D.HasKillingNorm) (R : SpinTorus D (B₀))
    (he : ε ≤ 1) (hd : δ ≤ 1) (ha : Antitone α) (hb : Antitone β)
    (hs : Simple X) (hl : μ.Occurs (ABPTV.inCoordinates ρP X).coaction)
    (hμ : D.IsHighestWeight μ (spinRows (e₀) α β))
    (hz : ∀ i, contents α β ε δ i = 0)
    (hc : (zeroSet (contents α β ε δ)).card = c) (hk : (ε + δ) % 2 = d)
    (hspec : PrincipalSpectrum P hθ D hD X.obj.lieAction x)
    (hm : LineMotion d x I)
    (laws : SplitOrdinaryCorrespondence) (ints : FinePrincipalIntegrals) :
    OrderedSpinImages P hθ D hD s K C.realAdjoint X μ x I d α β := by
  obtain ⟨hr, ht⟩ := full_zero_ranks ha hb he hd hz
  obtain ⟨f, _⟩ := exists_retained_frame ha hb he hd hr.symm ht.symm hc hk
  have hz₀ := retained_zero_contents he hd hr.symm ht.symm
  obtain ⟨hα, hβ⟩ := zero_spin_entries ha hb he hd hz
  rw [hα,hβ] at hμ
  intro y hy hi ho
  have hcard := retained_moving_card ha hb he hd hr.symm ht.symm hc hk hm
  have hd' : d ≤ 1 := hk ▸ Nat.le_of_lt_succ (Nat.mod_lt (ε + δ) (by decide : 0 < 2))
  obtain ⟨u, hu⟩ := principal_on_frame (f := f) P hθ D hD K C.realAdjoint C.ambientConnected
    hN hpos hm hy hi ho hp he hd hd' R hcard s hz₀ hs hl hμ hspec laws ints
  exact ⟨f.reorder u, fun _ _ hf ↦ hu _ hf⟩

include hpos in
theorem principal_whole_projection
    (hp : HasSignatureAction P) (hN : D.HasKillingNorm) (R : SpinTorus D (B₀))
    (he : ε ≤ 1) (hd : δ ≤ 1) (ha : Antitone α) (hb : Antitone β)
    (hs : Simple X) (hl : μ.Occurs (ABPTV.inCoordinates ρP X).coaction)
    (hμ : D.IsHighestWeight μ (spinRows (e₀) α β))
    (Λ : Q.C.DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hz : ∀ i, contents α β ε δ i = 0)
    (laws : SplitOrdinaryCorrespondence) (ints : FinePrincipalIntegrals) :
    let L := lines ((ε + δ) % 2) (contents α β ε δ) (fun i ↦ ((e₁).repr Λ.val.val i).re)
    ∀ I, LineMotion L.d L.x I → OrderedSpinImages P hθ D hD s K C.realAdjoint X μ L.x I L.d α β := by
  intro L I hm
  exact principal_whole_order P hθ D Q C hD K hpos s hp hN R he hd ha hb hs hl hμ hz rfl rfl
    (principal_whole_spectrum P hθ D Q C hD s hz Λ hχ) hm laws ints

#print axioms principal_whole_projection
end ClassicalFPP.SectionSeven
