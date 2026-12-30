import AlgebraicFPP.OrthogonalIntervalParabolic
import AlgebraicFPP.OrthogonalIntervalRefinement

/-! A parabolic between the original one and the parabolic of a
positive interval. The relative grading on that interval retains
every distinct original compact content. -/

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

local notation "Ix" => Fin a ⊕ Fin b
open SectionFour SectionSeven
variable {p q : ℕ} {α : Weight a} {β : Weight b} {t z : ℝ}
  {R : GradedRows α β ε δ t z p q} {X : HC.{0} ρP.pair}
  (I : ABPTV.BottomLayerInput C X)
local notation "C₀" => compactPlaneContent α β ε δ t
local notation "G₀" => planeGrade α β ε δ t

private theorem signed_root_coarsening (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (T V : D.h) (f : ℝ → ℝ) (hm : Monotone f) (ho : ∀ x, f (-x) = -f x)
    (he : ∀ i, ((e₀) i V).re = f ((e₀) i T).re)
    (γ : Q.C.h.root) :
    0 ≤ (C.root γ T).re → 0 ≤ (C.root γ V).re :=
  coarsen_root_sign (e₀) (U := T) (V := V) hm ho he
    ((oriented_restricted_root_range P hθ D Q C hD s hε hδ).le (Set.mem_range_self γ))

theorem signature_refined_parabolic (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hα : Antitone α) (hβ : Antitone β)
    (U : PositiveInterval α β ε δ t R.top R.bottom)
    (hne : ∃ i, (G₀) i = z)
    (hgrade : ∀ i, ((e₀) i C.compactGrading).re = (C₀) i)
    (V : D.h) (hV : ∀ i, ((e₀) i V).re = Sum.elim U.x U.y i) :
    ∃ y : C.Weight, C.Dominant (fun _ ↦ True) y ∧ y ≠ 0 ∧
      (∀ i, ((e₀) i (C.projectedParameterCompactGrading y)).re =
        intervalRefinement U.lower U.upper ((C₀) i)) ∧
      (∀ γ : Q.C.h.root, 0 ≤ (γ.val Q.grading).re →
        0 ≤ (C.root γ (C.projectedParameterCompactGrading y)).re) ∧
      ∀ γ : Q.C.h.root, 0 ≤ (C.root γ (C.projectedParameterCompactGrading y)).re →
        0 ≤ (C.root γ V).re := by
  let f := intervalRefinement U.lower U.upper
  have hf (i : Ix) : intervalGrade U.lower U.upper (f ((e₀) i C.compactGrading).re) =
      Sum.elim U.x U.y i := by
    rw [hgrade,intervalGrade_refinement U.positive U.le]
    cases i <;> rfl
  have hp : ∃ i, f ((e₀) i C.compactGrading).re ≠ 0 := by
    obtain ⟨i,hi⟩ := hne
    refine ⟨i, fun h ↦ ?_⟩
    have e := hf i
    rw [h,(U.included_grade (R := R) hα hβ i).mpr ((R.range_iff i).mpr hi)] at e
    simp [intervalGrade] at e
  obtain ⟨y,hy,hn,he,hs⟩ := signature_coarsening P hθ D Q C hD s hε hδ f
    (intervalRefinement_monotone U.positive U.le) (intervalRefinement_odd _ _) hp
  refine ⟨y,hy,hn,?_,?_,?_⟩
  · intro i
    rw [he,hgrade]
  · intro γ hγ
    apply hs
    change 0 ≤ (γ.val (C.includeCompact C.compactGrading)).re
    rwa [C.grading_eq]
  exact signed_root_coarsening P hθ D Q C hD s hε hδ _ V
    (intervalGrade U.lower U.upper) (intervalGrade_monotone _ _)
    (intervalGrade_odd _ _) (fun i ↦ by rw [hV,he,hf])

end ClassicalFPP.SectionSix
