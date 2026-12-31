import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalFrame
import AlgebraicFPP.SignatureRetainedMotion
import AlgebraicFPP.SpinRetainedOrdinary

/-! The oriented frame on the retained group preserves the ambient short side. -/

noncomputable section
set_option Elab.async false
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open CompactFactor SectionSeven Langlands.LinearAlgebraicGroups
open scoped Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD

open SectionSeven.Axes
variable {c d : ℕ}
local notation "Row₁" => CompactRowIndex (Fin ε) (Fin a)
local notation "Row₂" => CompactRowIndex (Fin δ) (Fin b)
open CliffordAlgebra SpinClifford SectionSeven.Axes.RealFrame LieModule
variable (s : PlaneSigns a b ε δ) {m n : ℕ} {α : Weight m} {β : Weight n}
local notation "e₀" => s.basis (basis₀)
variable [ρP : P.pairCoordinates.Presentation] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (K : ABPTV.CompactRealization A₀) [PreconnectedSpace K.K] (hP : P.AdjointDefinedOverReal)
open CategoryTheory
local notation "g₀" => SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
variable {μ : CompactType A₀} {X : HC.{0} ρP.pair}


theorem principal_retained_projection
    {x : Fin c → ℝ} {I : Finset (Fin c)}
    (hp : HasSignatureAction P) (hN : D.HasKillingNorm)
    (hc : ∀ x : ℂ ⊗[ℝ] A₀, x*x = x → x = 0 ∨ x = 1)
    (R : SpinTorus D (Basis.ofEquivFun
      (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)))
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (he : ε ≤ 1) (hd : δ ≤ 1) (ha : Antitone α) (hb : Antitone β)
    (hr : a = zeroRank α β ε δ) (ht : b = zeroRank β α δ ε)
    (hl : (zeroSet (SectionSeven.contents α β ε δ)).card = c) (hk : (ε + δ) % 2 = d)
    (hcard : 2 < Fintype.card (OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)))
    (hs : Simple X) (ho : μ.Occurs (ABPTV.inCoordinates ρP X).coaction)
    (hμ : D.IsHighestWeight μ (spinRows (e₀) 0 0))
    (hspec : PrincipalSpectrum P hθ D hD X.obj.lieAction x)
    (hm : LineMotion d x I)
    (laws : SplitOrdinaryCorrespondence) (ints : FinePrincipalIntegrals) :
    RetainedSpinImages P hθ D hD s K hP X μ x I d α β := by
  obtain ⟨f, hf⟩ := exists_retained_frame ha hb he hd hr ht hl hk
  have hz := retained_zero_contents he hd hr ht
  have hd' : d ≤ 1 := hk ▸ Nat.le_of_lt_succ (Nat.mod_lt (ε+δ) (by decide : 0 < 2))
  intro y hy hi hxy
  obtain ⟨u, hu⟩ := principal_on_frame (f := f) P hθ D hD K hP hc hN hpos
    hm hy hi hxy hp he hd hd' R hcard s hz hs ho hμ hspec laws ints
  exact ⟨f.reorder u, f.reorder_short hf u, fun _ _ h ↦ hu _ h⟩

#print axioms principal_retained_projection
end ClassicalFPP.SectionSix
