import AlgebraicFPP.OrthogonalRootCoarsening
import AlgebraicFPP.GradedCartan
import AlgebraicFPP.OrientedUnitaryLevel

/-! Existence of the parabolic which assigns grade one to a fixed
nonempty positive interval and contains the fine parabolic. -/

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

theorem signature_interval_parabolic (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hα : Antitone α) (hβ : Antitone β)
    (U : PositiveInterval α β ε δ t R.top R.bottom)
    (hne : ∃ i, (G₀) i = z)
    (hgrade : ∀ i, ((e₀) i C.compactGrading).re = (C₀) i) :
    ∃ (y : C.Weight) (hy : C.Dominant (fun _ ↦ True) y) (hny : y ≠ 0),
      (C.atWeight y hy hny).ContainsLambdaAParabolic I.lambdaA ∧
        ∀ i, ((e₀) i (C.atWeight y hy hny).compactGrading).re = Sum.elim U.x U.y i := by
  let f := intervalGrade U.lower U.upper
  have hf (i : Ix) : f ((e₀) i C.compactGrading).re = Sum.elim U.x U.y i := by
    rw [hgrade]
    cases i <;> rfl
  have hp : ∃ i, f ((e₀) i C.compactGrading).re ≠ 0 := by
    obtain ⟨j,hj⟩ := hne
    refine ⟨j,?_⟩
    rw [hf,(U.included_grade (R := R) hα hβ j).mpr ((R.range_iff j).mpr hj)]
    exact one_ne_zero
  obtain ⟨y,hy,hny,he,hs⟩ := signature_coarsening P hθ D Q C hD s hε hδ f
    (intervalGrade_monotone _ _) (intervalGrade_odd _ _) hp
  refine ⟨y,hy,hny,C.atWeight_contains_of_sign I.lambdaA y hy hny ?_,fun i ↦ (he i).trans (hf i)⟩
  intro x hx
  have ht : 0 ≤ (C.root x C.compactGrading).re := by
    change 0 ≤ (x.1 (C.includeCompact C.compactGrading)).re
    rw [C.grading_eq]
    exact I.contains x hx
  have hu := hs x ht
  change 0 ≤ (x.1 (C.includeCompact (C.projectedParameterCompactGrading y))).re at hu
  rwa [C.projectedParameterCompactGrading_root,Complex.ofReal_re] at hu

end ClassicalFPP.SectionSix
