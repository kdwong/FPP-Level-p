import AlgebraicFPP.OrthogonalIntervalSelection
import ClassicalFPP.SectionFiveQuaternionicUnitaryWeight

/-! One central translation puts the two rows of any positive interval
in the range of the nonnegative integral parametrization. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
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

include hg hα hβ in
omit [Subsingleton (Fin ε)] [Subsingleton (Fin δ)] in
theorem translated_interval_rows
    (h₁ : ∀ i, (e₀).repr I.weight (.inl i) = (((α i : ℝ) + t : ℝ) : ℂ))
    (h₂ : ∀ j, (e₀).repr I.weight (.inr j) = (((β j : ℝ) + t : ℝ) : ℂ)) :
    ∃ (ρ : Weight p) (σ : Weight q) (u : ℝ),
      Antitone ρ ∧ Antitone σ ∧
      SectionFive.quaternionicUnitaryWeight ρ σ =
        R.translatedWeight (e₀) (I.selectedLevi h23).lowestWeight u := by
  let m := ε + 2 * planesBelow U.x
  let n := δ + 2 * planesBelow U.y
  let u : ℝ := (m : ℝ) + n + p + q + 1 - t
  refine ⟨fun i ↦ α (R.top i) + m,fun j ↦ β (R.bottom j) + n,u,
    fun _ _ hij ↦ Nat.add_le_add_right (hα (R.top.monotone hij)) _,
    fun _ _ hij ↦ Nat.add_le_add_right (hβ (R.bottom.monotone hij)) _,?_⟩
  have h := (sub_eq_iff_eq_add.mpr (I.selectedLevi h23).weight_shift).symm
  have hx := U.first hα hβ
  have hy := U.second hα hβ
  rw [h]
  unfold SectionFive.quaternionicUnitaryWeight GradedRows.translatedWeight
  apply congrArg₂ (UnitaryWeight.mk (p := p) (q := q))
  · funext i
    simp only [map_sub,Finsupp.sub_apply,h₁,
      intervalShift_top P hθ D Q C hD s hx hy U.y_nonneg hg]
    simp [u,m,n]
    <;> ring
  funext j
  simp only [map_sub,Finsupp.sub_apply,h₂,
    intervalShift_bottom P hθ D Q C hD s hx hy U.x_nonneg hg]
  simp [u,m,n]
  <;> ring

end ClassicalFPP.SectionSix
