import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.SelectedPower
import AlgebraicFPP.FineParameter

/-! Coarsening a grading preserves every forced zero in the
coordinates of the fine radical. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false

namespace ClassicalFPP.BottomLayerCartan

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "𝔤" => ℂ ⊗[ℝ] g₀

open SectionThree SectionSix Module

variable {X : HC.{0} ρP.pair} (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement P)

local notation "Qₐ" => C.projectedParameterParabolic I.lambdaA I.projection.2.1
  (C.ne_zero_of_containsLambdaAParabolic I.lambdaA I.contains)
local notation "Cₐ" => C.atWeight I.lambdaA I.projection.2.1
  (C.ne_zero_of_containsLambdaAParabolic I.lambdaA I.contains)

theorem fine_grading_pos (α : Q.C.h.root)
    (hα : 0 < (Q.C.rootSystem.root α Q.grading).re) :
    0 < (Q.C.rootSystem.root α (Qₐ).grading).re := by
  change 0 < (α.1 (C.includeCompact (C.projectedParameterCompactGrading I.lambdaA))).re
  rw [C.projectedParameterCompactGrading_root, Complex.ofReal_re]
  by_contra! hn
  let β := Q.C.rootSystem.reflectionPerm α α
  have hβ : Q.C.rootSystem.root β = -Q.C.rootSystem.root α :=
    Q.C.rootSystem.root_eq_neg_iff.mpr rfl
  have hr : C.root β = -C.root α := by
    ext T
    exact congrArg (fun w : Module.Dual ℂ Q.C.h ↦ w (C.includeCompact T)) hβ
  have hg : β.1 Q.grading = -(α.1 Q.grading) :=
    congrArg (fun w : Module.Dual ℂ Q.C.h ↦ w Q.grading) hβ
  have hb := I.contains β (by rwa [hr,map_neg,neg_nonneg])
  rw [hg, Complex.neg_re, neg_nonneg] at hb
  exact (not_lt_of_ge hb) hα

theorem fine_character_equality
    (Λ : Q.C.DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter) :
    Q.C.centralCharacter (C.fineParameter I h23) = Λ.centralCharacter :=
  (Cₐ).selected_character_equality (C.atProjection I) h23 Λ hχ

theorem fine_zero_grade {T E : Type} [Fintype T] [DecidableEq T]
    (hC : P.StableCartan Q.C) (e : Basis T ℂ (Dual ℂ Q.C.h))
    (he : Set.range Q.C.rootSystem.root = compactRowCoordinateRoots E e)
    (ho : ∀ x : Dual ℂ Q.C.h, Q.C.centralCharacter (x.comp C.thetaCartan) =
      Q.C.centralCharacter x → ∃ i, e.repr x i = 0)
    (c : T → ℝ) (hn : ∀ i, 0 ≤ c i) (hg : ∀ i, (e i Q.grading).re = c i)
    (hz : ∃ j, c j = 0)
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (Λ : Q.C.DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter) :
    ∃ i, c i = 0 ∧ (e.repr (C.fineParameter I h23) i).re = 0 := by
  exact (Cₐ).selected_zero_grade (C.atProjection I) h23 hC e he ho Q.grading c
    hn hg (C.fine_grading_pos I) hz H hH Λ hχ

end ClassicalFPP.BottomLayerCartan
