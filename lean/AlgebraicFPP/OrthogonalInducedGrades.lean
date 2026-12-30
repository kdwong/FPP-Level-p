import AlgebraicFPP.OrthogonalIntervalSeries
import AlgebraicFPP.OrthogonalPositiveGrades
import AlgebraicFPP.OrthogonalIntervalParabolic
import AlgebraicFPP.OrthogonalGradeInterval

/-! The common fine parameter gives precisely the spectral labels
appearing on every positive interval. -/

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
open CompactFactor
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
local notation "coords" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)

variable (s : PlaneSigns a b ε δ)
local notation "e₀" => s.basis (basis₀)

open SectionFour SectionSeven
variable {α : Weight a} {β : Weight b} {t : ℝ}
  {X : HC.{0} ρP.pair} {μ : CompactType A₀}
  (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement P)
local notation "G₀" => planeGrade α β ε δ t
local notation "G₁" r:arg => GradedRows.atGrade α β ε δ t r
local notation "e₁" => s.fullBasis (signatureOriginalFullCartanDualBasis (Fin ε)
  (Fin a) (Fin δ) (Fin b) P hθ D Q C hD)
local notation "v₁" => (fun i ↦ ((e₁).repr (C.fineParameter I h23) i).re)

theorem realized_grades_of_induction [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
    (K : ABPTV.CompactRealization A₀) (hp : HasSignatureAction P)
    (hε : ε ≤ 1) (hδ : δ ≤ 1) (hα : Antitone α) (hβ : Antitone β)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (hμ : I.lowestType = μ) (hH : ABPTV.IsHermitian ρP X)
    (h₁ : ∀ i, (e₀).repr I.weight (.inl i) = (((α i : ℝ) + t : ℝ) : ℂ))
    (h₂ : ∀ j, (e₀).repr I.weight (.inr j) = (((β j : ℝ) + t : ℝ) : ℂ))
    (hgrade : ∀ i, ((e₀) i C.compactGrading).re = compactPlaneContent α β ε δ t i)
    (hs : ∀ z, 0 < z → (∃ i, (G₀) i = z) →
      ∀ (U : PositiveInterval α β ε δ t (G₁ z).top (G₁ z).bottom)
        (y : C.Weight) (hy : C.Dominant (fun _ ↦ True) y) (hne : y ≠ 0)
        (hc : (C.atWeight y hy hne).ContainsLambdaAParabolic I.lambdaA),
        (∀ i, ((e₀) i (C.atWeight y hy hne).compactGrading).re = Sum.elim U.x U.y i) →
        IntervalSeries P hθ D _ (C.atWeight y hy hne) hD s (C.onGrading y hy hne I hc) h23 (G₁ z)) :
    RealizedGrades α β ε δ t (e₀) X μ I.weight h23 (v₁) := by
  intro z hz hne
  obtain ⟨U⟩ := (G₁ z).interval hz hne
  obtain ⟨y,hy,hny,hc,hg⟩ := signature_interval_parabolic P hθ D Q C hD s I
    (R := G₁ z) hε hδ hα hβ U hne hgrade
  have h := hs z hz hne U y hy hny hc hg
  have hψ := C.fineParameter_onGrading I h23 y hy hny hc
  rw [← hψ]
  exact realized_of_interval_series P hθ D _ (C.atWeight y hy hny) hD s
    (C.onGrading y hy hny I hc) h23 (R := G₁ z) K hp hε hδ hα hβ hz hne hpos hμ hH h₁ h₂ U hg h

end ClassicalFPP.SectionSix
