import AlgebraicFPP.UnitarySummandInputs
import AlgebraicFPP.OrthogonalInducedGrades
import AlgebraicFPP.OrthogonalContentSymmetry
import AlgebraicFPP.OrthogonalRelativeSeries

/-! Labelled positive factors of an integral or spin lowest type. -/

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

/-- The ordinary unitary series on the planes of a fixed positive
grade, with the action and conjugation of the ordinary unitary group. -/
def HasPlaneInduction {p q : ℕ} {z : ℝ} (R : GradedRows α β ε δ t z p q) : Prop :=
  ∃ (A' g' : Type) (_ : CommRing A') (_ : HopfAlgebra ℝ A')
    (_ : LieRing g') (_ : LieAlgebra ℂ g') (P' : GKCoordinates (ℂ ⊗[ℝ] A') g')
    (_ : P'.Presentation) (F : UnitarySignatureContext P' p q) (N : UnitaryMatrixCoordinates F),
    N.IsStandard ∧ N.SummandRules ∧ PlaneInduction P hθ D Q C hD s I h23 N R

theorem realized_grades_of_plane_induction [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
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
        HasPlaneInduction P hθ D _ (C.atWeight y hy hne) hD s (C.onGrading y hy hne I hc) h23 (G₁ z)) :
    RealizedGrades α β ε δ t (e₀) X μ I.weight h23 (v₁) := by
  refine realized_grades_of_induction P hθ D Q C hD s I h23 K hp hε hδ hα hβ
    hpos hμ hH h₁ h₂ hgrade ?_
  intro z hz hne U y hy hny hc hg
  obtain ⟨A',g',_,_,_,_,P',_,F,N,hstd,hcls,hind⟩ := hs z hz hne U y hy hny hc hg
  have hsym := signature_content_symmetry P hθ D Q C hD s I h23
    hα hβ h₁ h₂ hgrade hε hδ
  rw [← C.fineParameter_onGrading I h23 y hy hny hc] at hsym
  exact interval_series_of_relative_induction P hθ D _ (C.atWeight y hy hny) hD s
    (C.onGrading y hy hny I hc) h23 (R := G₁ z) U hα hβ hg N K hp hε hδ hz hne
    hpos h₁ h₂ hstd hcls hsym hind

end ClassicalFPP.SectionSix
