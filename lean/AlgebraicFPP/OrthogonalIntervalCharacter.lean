import AlgebraicFPP.OrthogonalIntervalTrace
import AlgebraicFPP.OrthogonalIntervalSelection

/-! The full infinitesimal character on a positive orthogonal
component, in the chosen oriented Cartan coordinates. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 530000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open SectionSeven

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
local notation "coords" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)

variable (s : PlaneSigns a b ε δ)
local notation "e₀" => s.basis (basis₀)

local notation "basis₁" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P hθ D Q C hD
local notation "e₁" => s.fullBasis (basis₁)

variable {p q : ℕ} {α : Weight a} {β : Weight b} {t z : ℝ}
  {R : GradedRows α β ε δ t z p q}
  {X : HC.{0} ρP.pair}
  (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement P)
  (U : PositiveInterval α β ε δ t R.top R.bottom)
  (hα : Antitone α) (hβ : Antitone β)
  (hg : ∀ i, (s.basis (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
    P D hθ hD) i C.compactGrading).re = Sum.elim U.x U.y i)

include hg in
theorem oriented_interval_grading :
    ∀ i, ((e₁) i Q.grading).re = U.fullGrade i := by
  intro i
  rw [← C.grading_eq]
  cases i with
  | inl i =>
    rw [s.full_restrict (basis₁) (basis₀) C.includeCompact i
      (signature_full_dualBasis_restrict_plane (Fin ε) (Fin a) (Fin δ) (Fin b)
        P hθ D Q C hD i) C.compactGrading]
    exact hg i
  | inr i =>
    rw [s.full_extra (basis₁) C.includeCompact i
      (signature_full_dualBasis_restrict_unpaired (Fin ε) (Fin a) (Fin δ) (Fin b)
        P hθ D Q C hD i) C.compactGrading]
    rfl

include hg hα hβ in
theorem oriented_interval_spectrum (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hz : 0 < z) (hne : ∃ i, planeGrade α β ε δ t i = z)
    {d : UnitaryBlockDatum p q} (hd : d.IsValid) (u : ℝ)
    (ψ : Dual ℂ Q.C.h) (hm : R.Matches d (U.siteOffset u))
    (hχ : d.LabelledCharacter (fun j ↦ ((e₁).repr (ψ - Q.rhoU) (R.fullIndex j)).re + u))
    (k : Fin d.length) :
    BlockSpectrum (fullPlaneContent α β ε δ t) (fun i ↦ ((e₁).repr ψ i).re)
      (d.block k) (R.shift (U.siteOffset u)) := by
  have h := U.block_spectrum (e₁) (oriented_full_roots P hθ D Q C hD s hε hδ)
    (oriented_interval_grading P hθ D Q C hD s U hg) hε hδ hα hβ hz hne hd u
    (ψ - Q.rhoU) hm hχ k
  rwa [sub_add_cancel] at h

end ClassicalFPP.SectionSix
