import AlgebraicFPP.SignatureTailEmbedding
import AlgebraicFPP.SignatureProjectionSupport
import AlgebraicFPP.SpinTailVanishing

/-! The zero eigenspace of the projected grading for the genuine lattice. -/

noncomputable section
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
attribute [local instance 100] LieRing.ofAssociativeRing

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

local notation "dC" => @signatureCartanDiagonalCoordinate (Fin ε) (Fin a) (Fin δ) (Fin b)

local notation "d₀" => (dC) (fun i ↦ (basis₀) i C.compactGrading)

open SectionSeven
variable {r t : ℕ} (hr : r ≤ a) (ht : t ≤ b)
local notation "j₀" => tailAxes (ε := ε) (δ := δ) hr ht
local notation "S₀" => Set.range (j₀)

variable {α : Weight a} {β : Weight b} (s : PlaneSigns a b ε δ)
local notation "ec" => s.basis (basis₀)
local notation "x₀" => (fun i ↦ SectionSeven.contents α β ε δ (.inl i))

include hr ht in
theorem signature_spin_support
    (ha : Antitone α) (hb : Antitone β) (he : ε ≤ 1) (hd : δ ≤ 1)
    (hm : r = zeroRank α β ε δ) (hn : t = zeroRank β α δ ε)
    (hz : ¬ ∀ i, SectionSeven.contents α β ε δ i = 0)
    (hnz : 2 < Fintype.card (OrthogonalCompactIndex (Fin ε) (Fin r) (Fin δ) (Fin t)))
    (hg : C.compactGrading = C.projectedParameterCompactGrading
      (realCoordinateWeightMap (ec) (x₀))) :
    ∀ i, (ec) i C.compactGrading = 0 ↔ SectionSeven.contents α β ε δ (.inl i) = 0 :=
  signature_projection_support P hθ D Q C hD s he hd
    (proper_tail_metric hr ht ha hb he hd hm hn hz hnz) (x₀) hg

theorem signature_spin_kernel
    (ha : Antitone α) (hb : Antitone β) (he : ε ≤ 1) (hd : δ ≤ 1)
    (hm : r = zeroRank α β ε δ) (hn : t = zeroRank β α δ ε)
    (hs : ∀ i, (ec) i C.compactGrading = 0 ↔ SectionSeven.contents α β ε δ (.inl i) = 0) :
    ∀ i, (d₀) i = 0 ↔ i ∈ S₀ := by
  apply signature_tail_kernel P hθ D Q C hD hr ht s
  · intro i
    rw [hm]
    exact (hs (.inl i)).trans (zero_iff_tail ha hb he hd i)
  intro i
  rw [hn]
  exact (hs (.inr i)).trans (zero_iff_tail hb ha hd he i)

end ClassicalFPP.SectionSix
