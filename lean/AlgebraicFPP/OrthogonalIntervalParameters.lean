import AlgebraicFPP.OrthogonalTranslatedRows
import AlgebraicFPP.OrthogonalTranslatedSymmetry
import AlgebraicFPP.OrthogonalIntervalCharacter

/-! The translated compact weight and the parameter on every positive
grade determine a valid unitary datum with all split labels retained. -/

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

local notation "c₀" => fullPlaneContent α β ε δ t

include hg hα hβ in
theorem interval_unitary_datum
    (hε : ε ≤ 1) (hδ : δ ≤ 1) (hz : 0 < z) (hne : ∃ i, planeGrade α β ε δ t i = z)
    (h₁ : ∀ i, (e₀).repr I.weight (.inl i) = (((α i : ℝ) + t : ℝ) : ℂ))
    (h₂ : ∀ j, (e₀).repr I.weight (.inr j) = (((β j : ℝ) + t : ℝ) : ℂ))
    (ψ : Dual ℂ Q.C.h)
    (hs : SymmetricDifferences (c₀) (fun i ↦ ((e₁).repr ψ i).re - (c₀) i)) :
    ∃ (d : UnitaryBlockDatum p q) (u : ℝ), d.IsValid ∧
      d.lowestWeight = R.translatedWeight (e₀) (I.selectedLevi h23).lowestWeight u ∧
      d.LabelledCharacter (fun j ↦ ((e₁).repr (ψ - Q.rhoU) (R.fullIndex j)).re + u) := by
  obtain ⟨ρ,σ,u,hρ,hσ,hw⟩ := translated_interval_rows P hθ D Q C hD s I h23
    (R := R) U hα hβ hg h₁ h₂
  have hR (d : UnitaryBlockDatum p q) (he : d.lowestWeight = SectionFive.quaternionicUnitaryWeight ρ σ) :
      R.Matches d (U.siteOffset u) :=
    selected_interval_sites P hθ D Q C hD s I h23 (R := R) U hα hβ hg
      h₁ h₂ u (he.trans hw)
  obtain ⟨d,hd,he,hχ⟩ := GradedRows.translated_datum hα hβ hz hρ hσ hR
    (fun i ↦ ((e₁).repr ψ i).re) hs
  refine ⟨d,u,hd,he.trans hw,?_⟩
  have h := U.rhoU_coordinate (R := R) (e₁) (oriented_full_roots P hθ D Q C hD s hε hδ)
    (oriented_interval_grading P hθ D Q C hD s U hg) hε hδ hα hβ
  have heq : (fun j ↦ ((e₁).repr (ψ - Q.rhoU) (R.fullIndex j)).re + u) =
      (fun j ↦ ((e₁).repr ψ (R.fullIndex j)).re + R.shift (U.siteOffset u)) := by
    funext j
    rw [map_sub,Finsupp.sub_apply,h j,Complex.sub_re,Complex.ofReal_re,U.spectral_shift hne]
    ring
  rwa [heq]

end ClassicalFPP.SectionSix
