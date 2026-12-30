import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.OrthogonalCoarsening

/-! The parabolic attached to a positive interval of contents.
The grading may have additional equalities on the chosen Cartan. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 490000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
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
local notation "basis₁" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P hθ D Q C hD

variable (s : PlaneSigns a b ε δ)
local notation "e" => s.basis (basis₀)

open private ClassicalFPP.SectionSix.grading_metric ClassicalFPP.SectionSix.grading_orthogonality
  from ClassicalFPP.SectionSixBottomInput

private theorem parabolic_of_monotone {A B g I E : Type} [CommRing A] [HopfAlgebra ℝ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℝ g]
    [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
    [Fintype I] [DecidableEq I] {P : CartanPair A g} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P}
    {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
    (base : Basis I ℂ (Dual ℂ D.h))
    (hd : ∀ i j, D.weightForm (base i) (base i) = D.weightForm (base j) (base j))
    (hoff : Nonempty E ∨ 3 ≤ Fintype.card I →
      ∀ i j, i ≠ j → D.weightForm (base i) (base j) = 0)
    (hr : Set.range C.root = compactRowCoordinateRoots E base)
    (U : D.h) (c : I → ℝ) (f : ℝ → ℝ)
    (hm : Monotone f) (ho : ∀ x, f (-x) = -f x)
    (hu : ∀ i, (base i U).re = c i)
    (hg : ∀ i, (base i C.compactGrading).re = f (base i U).re) :
    C.ContainsLambdaAParabolic (realCoordinateWeightMap base c) := by
  intro x hx
  have h := hr.le (Set.mem_range_self x)
  have hp := (ClassicalFPP.SectionSix.grading_metric base D.weightForm D.symmetric D.positive
    hd hoff U c hu (C.root x) h).mp hx
  rw [← C.grading_eq]
  exact coarsen_root_sign base hm ho hg h hp

local notation "coords" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD

/-- Weakly increasing odd functions of the contents preserve
the weak sign of every restricted root. -/
theorem coarsened_parabolic (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (c : Fin a ⊕ Fin b → ℝ) (f : ℝ → ℝ) (hm : Monotone f) (ho : ∀ x, f (-x) = -f x)
    (hg : ∀ i, ((e) i C.compactGrading).re = f (c i)) :
    C.ContainsLambdaAParabolic (realCoordinateWeightMap (e) c) := by
  let U := (coords).symm fun i ↦ (flipBy s.flip c i : ℂ)
  have hu (i) : ((basis₀) i U).re = flipBy s.flip c i := by
    rw [signatureChosenCompactDualBasis_apply]
    change ((coords) U i).re = _
    rw [show (coords) U = _ from LinearEquiv.apply_symm_apply _ _]
    rfl
  have h (i) : ((basis₀) i C.compactGrading).re = f ((basis₀) i U).re := by
    rw [hu,s.grading (basis₀) _ _ hg]
    simp only [flipBy]
    split <;> simp [ho]
  rw [s.weightMap]
  exact parabolic_of_monotone (E := Fin ((ε + δ) % 2) ⊕ (Fin ε × Fin δ)) C (basis₀)
    (signature_compact_weightForm_diagonal_eq P hθ D Q C hD hε hδ)
    (fun h i j hij ↦ signature_compact_weightForm_off_diagonal P hθ D Q C hD hε hδ
      (ClassicalFPP.SectionSix.grading_orthogonality hε hδ h i j hij) i j hij)
    (signature_original_restricted_root_range P hθ D Q C hD hε hδ)
    U (flipBy s.flip c) f hm ho hu h

variable {α : Weight a} {β : Weight b}
  (hε : ε ≤ 1) (hδ : δ ≤ 1)
  (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
  (hα : Antitone α) (hβ : Antitone β)

/-- Theorem 2.3 may be applied to the parabolic with the entire
interval of contents [l,h] at grade one. -/
def intervalInput (l h : ℝ) (t : ℝ) (ht : 0 ≤ t)
    (w : Dual ℂ D.h) (hw : C.IsRealWeight w)
    (hi : ∀ i, (e).repr w (.inl i) = (((α i : ℝ) + t : ℝ) : ℂ))
    (hj : ∀ j, (e).repr w (.inr j) = (((β j : ℝ) + t : ℝ) : ℂ))
    (hdom : C.Dominant (fun _ ↦ True) (w + (2 : ℂ) • D.rho))
    (hg : ∀ i, ((e) i C.compactGrading).re =
      intervalGrade l h (Sum.elim (rowContent α β ε δ t) (rowContent β α δ ε t) i))
    (X : HC.{0} ρP.pair) (μ : CompactType A₀)
    (hX : (ABPTV.inCoordinates ρP X).IsIrreducible) (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)
    (hμ : D.IsHighestWeight μ w) : ABPTV.BottomLayerInput C X := by
  let c := Sum.elim (rowContent α β ε δ t) (rowContent β α δ ε t)
  have hd := compactDominant_of_real_highest C (μ := w) hw hμ
  have hproj := oriented_lemma61 P hθ D Q C hD s hε hδ hpos w hα hβ t ht hi hj hdom
  exact ⟨μ, w, realCoordinateWeightMap (e) c, hX, hlow, hμ, hd, hproj,
    coarsened_parabolic P hθ D Q C hD s hε hδ c (intervalGrade l h)
      (intervalGrade_monotone l h) (intervalGrade_odd l h) hg⟩

end ClassicalFPP.SectionSix
