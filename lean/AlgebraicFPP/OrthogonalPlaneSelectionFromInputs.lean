import AlgebraicFPP.RelativePacketCriterion
import AlgebraicFPP.OrthogonalNestedPlaneInduction
import SharedGK.Modules.Basic
import AlgebraicFPP.OrthogonalPlaneInduction
import AlgebraicFPP.OrthogonalRefinedSelection
import AlgebraicFPP.OrthogonalPlaneGrades
import AlgebraicFPP.SelectedRealParameter
import AlgebraicFPP.UnitarySummandInputs

/-! Selection of the unitary series at every positive interval,
using the real infinitesimal character of the given module. -/
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxHeartbeats 1200000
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

local notation "Ix" => Fin a ⊕ Fin b
open SectionFour SectionSeven
variable {p q : ℕ} {α : Weight a} {β : Weight b} {t z : ℝ}
  {R : GradedRows α β ε δ t z p q} {X : HC.{0} ρP.pair}
  (I : ABPTV.BottomLayerInput C X)
local notation "C₀" => compactPlaneContent α β ε δ t
local notation "G₀" => planeGrade α β ε δ t



open LieModule CategoryTheory

theorem has_plane_induction [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
    (K : ABPTV.CompactRealization A₀) (hu : UnitarySummandInputs)
    {J : PositiveCartan (𝔤)} (Λ : J.DominantRealParameter)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hz : 0 < z)
    (h₁ : ∀ i, (e₀).repr I.weight (.inl i) = (((α i : ℝ) + t : ℝ) : ℂ))
    (h₂ : ∀ j, (e₀).repr I.weight (.inr j) = (((β j : ℝ) + t : ℝ) : ℂ))
    (h23 : ABPTV.Theorem23Statement P)
    (hε : ε ≤ 1) (hδ : δ ≤ 1) (hα : Antitone α) (hβ : Antitone β)
    (U : PositiveInterval α β ε δ t R.top R.bottom)
    (hne : ∃ i, (G₀) i = z)
    (hgrade : ∀ i, ((e₀) i C.compactGrading).re = (C₀) i)
    (w : C.Weight) (hw : C.Dominant (fun _ ↦ True) w) (hn : w ≠ 0)
    (hc : (C.atWeight w hw hn).ContainsLambdaAParabolic I.lambdaA)
    (hg : ∀ i, ((e₀) i (C.atWeight w hw hn).compactGrading).re = Sum.elim U.x U.y i) :
    HasPlaneInduction P hθ D _ (C.atWeight w hw hn) hD s (C.onGrading w hw hn I hc) h23 R := by
  have hp : 0 < p + q := by
    obtain ⟨i,hi⟩ := hne
    obtain ⟨j,_⟩ := (R.range_iff i).mpr hi
    exact Fin.pos (finSumFinEquiv j)
  refine C.of_refined_packet I h23
    (fun ξ ↦ (∀ i, (e₀).repr ξ (.inl i) = (((α i : ℝ) + t : ℝ) : ℂ)) ∧
      ∀ j, (e₀).repr ξ (.inr j) = (((β j : ℝ) + t : ℝ) : ℂ))
    (fun H ↦ ∀ i, ((e₀) i H).re = Sum.elim U.x U.y i)
    (fun H ↦ ∀ i, ((e₀) i H).re = intervalRefinement U.lower U.upper ((C₀) i))
    (by
      intro A _ _ T _ V L
      exact HasPlaneInduction P hθ D T V hD s L h23 R)
    w hw hn hc ⟨h₁,h₂⟩ hg
    (signature_refined_selection P hθ D Q C hD s (R := R)
      I h23 hε hδ hα hβ U hne hgrade w hw hn hc hg) ?_
  intro A _ _ T _ V L he hv A' _ _ T' _ V' M μ₀ a₀ hm ha
  subst μ₀
  subst a₀
  intro Z hf heq ν hsub
  have hr := Z.parameter_real ((ABPTV.inCoordinates_simple ρP X).mpr I.irreducible) Λ hχ
  exact plane_induction_of_relative_packet P hθ D T V hD s L h23 (R := R) U hα hβ hv
    K hε hδ hz he.1 he.2 T' V' M Z hf heq hr (ν := ν) hsub hu hp

end ClassicalFPP.SectionSix
