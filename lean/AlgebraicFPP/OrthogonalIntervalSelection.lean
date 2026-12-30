import AlgebraicFPP.IntervalProjection
import AlgebraicFPP.OrientedFullCartan
import AlgebraicFPP.OrthogonalIntervalWeight

/-! The lowest weight of a translated unitary summand of the
corresponding Levi representation determines the two site rows. -/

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

namespace GradedRows

/-- Restriction to the two compact rows of the selected component,
followed by translation by a common determinant character. -/
def translatedWeight {H : Type} [AddCommGroup H] [Module ℂ H]
    (T : GradedRows α β ε δ t z p q)
    (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ H)) (ξ : Dual ℂ H) (u : ℝ) :
    UnitaryWeight p q where
  top i := (e.repr ξ (.inl (T.top i))).re + u
  bottom i := (e.repr ξ (.inr (T.bottom i))).re + u

end GradedRows

include hα hβ hg in
omit [Subsingleton (Fin ε)] [Subsingleton (Fin δ)] in
theorem selected_interval_sites
    (h₁ : ∀ i, (e₀).repr I.weight (.inl i) = (((α i : ℝ) + t : ℝ) : ℂ))
    (h₂ : ∀ j, (e₀).repr I.weight (.inr j) = (((β j : ℝ) + t : ℝ) : ℂ))
    {d : UnitaryBlockDatum p q} (u : ℝ)
    (hw : d.lowestWeight = R.translatedWeight (e₀) (I.selectedLevi h23).lowestWeight u) :
    R.Matches d (U.siteOffset u) := by
  have h := (sub_eq_iff_eq_add.mpr (I.selectedLevi h23).weight_shift).symm
  have hx := U.first hα hβ
  have hy := U.second hα hβ
  apply U.matches_of_lowest hα hβ d u
  · intro i
    rw [hw,h]
    simp only [GradedRows.translatedWeight,map_sub,Finsupp.sub_apply,h₁]
    simp
    simpa using congrArg Complex.re (intervalShift_top P hθ D Q C hD s hx hy U.y_nonneg hg i)
  intro j
  rw [hw,h]
  simp only [GradedRows.translatedWeight,map_sub,Finsupp.sub_apply,h₂]
  simp
  simpa using congrArg Complex.re (intervalShift_bottom P hθ D Q C hD s hx hy U.x_nonneg hg j)

end ClassicalFPP.SectionSix
