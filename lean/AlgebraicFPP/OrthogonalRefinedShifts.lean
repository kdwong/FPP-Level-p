import AlgebraicFPP.OrthogonalRefinedTrace
import AlgebraicFPP.OrthogonalPlaneContribution

/-! The noncompact determinant weight on each row of the refined
parabolic is the interval contribution plus the unitary shift. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 530000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionSix
open SectionSeven

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "coords" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)

variable (s : PlaneSigns a b ε δ)
local notation "e₀" => s.basis (basis₀)

open SectionFour
variable {p q : ℕ} {α : Weight a} {β : Weight b} {t z : ℝ}
  {R : GradedRows α β ε δ t z p q} {d : UnitaryBlockDatum p q} {r : ℝ}

variable (U : PositiveInterval α β ε δ t R.top R.bottom)
  (hα : Antitone α) (hβ : Antitone β) (hz : 0 < z)
  (hd : d.IsValid) (hm : R.Matches d r)
  (hv : ∀ i, (s.basis (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
    P D hθ hD) i C.compactGrading).re =
      intervalRefinement U.lower U.upper (compactPlaneContent α β ε δ t i))


include hv in
theorem refined_plane_grades (i : Fin a ⊕ Fin b) :
    ((e₀) i C.compactGrading).re = Sum.elim U.refinedX U.refinedY i := by
  rw [hv]
  cases i <;> rfl

include hv hα hβ hz hd hm

theorem refined_shift_top (i : Fin p) :
    (e₀).repr C.noncompactShift (.inl (R.top i)) =
      (δ : ℂ) + 2 * planesBelow U.y + q + d.noncompactShift true (d.topBlock i) := by
  have he : U.refinedX (R.top i) = (d.block (d.topBlock i)).content - R.shift r :=
    U.refined_centres hα hβ hz hd hm (.inl i)
  have hi : 0 < U.refinedX (R.top i) := by
    rw [he]
    exact (U.refined_positive hα hβ hz hd hm (.inl i)).1
  have ht := (U.refined_contributions hα hβ hz hd hm (.inl i)).2
  rw [planeContribution_top P hθ D Q C hD s U.refinedY_nonneg
    (refined_plane_grades P hθ D Q C hD s (R := R) U hv) _ hi,he]
  simp only [Sum.elim_inl] at ht
  rw [ht]
  push_cast
  ring

theorem refined_shift_bottom (j : Fin q) :
    (e₀).repr C.noncompactShift (.inr (R.bottom j)) =
      (ε : ℂ) + 2 * planesBelow U.x + p + d.noncompactShift false (d.bottomBlock j) := by
  have he : U.refinedY (R.bottom j) = (d.block (d.bottomBlock j)).content - R.shift r :=
    U.refined_centres hα hβ hz hd hm (.inr j)
  have hj : 0 < U.refinedY (R.bottom j) := by
    rw [he]
    exact (U.refined_positive hα hβ hz hd hm (.inr j)).1
  have ht := (U.refined_contributions hα hβ hz hd hm (.inr j)).1
  rw [planeContribution_bottom P hθ D Q C hD s U.refinedX_nonneg
    (refined_plane_grades P hθ D Q C hD s (R := R) U hv) _ hj,he]
  simp only [Sum.elim_inr] at ht
  rw [ht]
  push_cast
  ring

end ClassicalFPP.SectionSix
