import AlgebraicFPP.UnitarySummandInputs
import AlgebraicFPP.OrthogonalPlaneSelectionFromInputs

/-! Positive grades of an orthogonal module with given real infinitesimal character. -/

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


open SectionThree

open LieModule

theorem realized_grades_of_inputs [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
    (K : ABPTV.CompactRealization A₀) (hp : HasSignatureAction P)
    (hu : UnitarySummandInputs)
    {J : PositiveCartan (𝔤)} (Λ : J.DominantRealParameter)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hε : ε ≤ 1) (hδ : δ ≤ 1) (hα : Antitone α) (hβ : Antitone β)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (hμ : I.lowestType = μ) (hH : ABPTV.IsHermitian ρP X)
    (h₁ : ∀ i, (e₀).repr I.weight (.inl i) = (((α i : ℝ) + t : ℝ) : ℂ))
    (h₂ : ∀ j, (e₀).repr I.weight (.inr j) = (((β j : ℝ) + t : ℝ) : ℂ))
    (hgrade : ∀ i, ((e₀) i C.compactGrading).re = compactPlaneContent α β ε δ t i)
    : RealizedGrades α β ε δ t (e₀) X μ I.weight h23 (v₁) := by
  refine realized_grades_of_plane_induction P hθ D Q C hD s I h23 K hp hε hδ hα hβ
    hpos hμ hH h₁ h₂ hgrade ?_
  intro z hz hne U w hw hn hc hg
  exact has_plane_induction P hθ D Q C hD s (R := G₁ z) I K hu Λ hχ hz h₁ h₂
    h23 hε hδ hα hβ U hne hgrade w hw hn hc hg

end ClassicalFPP.SectionSix
