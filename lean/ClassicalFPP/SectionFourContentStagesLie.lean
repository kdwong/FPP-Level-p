import ClassicalFPP.SectionFourContentTransformGrading

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable (c : Fin n → ℝ) (F : ℝ → ℝ) (hodd : ∀ x, F (-x) = -F x)

include hodd in
/-- An odd transformation preserves every vanishing original root,
including roots relating opposite signed content levels. -/
theorem contentTransform_root_zero (α : (originalNativeFullCartan n).root)
    (hα : (α.1 (originalNativeFullCartanParameter n c)).re = 0) :
    (α.1 (originalNativeFullCartanParameter n (F ∘ c))).re = 0 := by
  obtain ⟨p, q, _, he⟩ := originalNativeFull_root_real_coordinates n α
  rw [he] at hα ⊢
  rw [signedRealDiagonal_comp_odd F hodd, signedRealDiagonal_comp_odd F hodd]
  exact sub_eq_zero.mpr (congrArg F (sub_eq_zero.mp hα))

include hodd in
/-- The original fine Levi is contained in the Levi of every odd
transformation of its content grading. -/
theorem originalGradedLevi_le_contentTransform :
    originalGradedLevi n c ≤ originalGradedLevi n (F ∘ c) := by
  change (originalGradedLevi n c).toSubmodule ≤ (originalGradedLevi n (F ∘ c)).toSubmodule
  rw [originalGradedLevi_root_space, originalGradedLevi_root_space]
  refine sup_le le_sup_left (iSup_le fun α ↦ iSup_le fun hα ↦ ?_)
  exact le_sup_of_le_right (le_iSup_of_le α
    (le_iSup_of_le (contentTransform_root_zero n c F hodd α hα) le_rfl))

/-- The actual relative parabolic in the transformed Levi. -/
abbrev contentStagesParabolicLie :=
  (originalGradedParabolic n c).comap (originalGradedLevi n (F ∘ c)).incl

def contentStagesParabolicLieMap : contentStagesParabolicLie n c F →ₗ⁅ℂ⁆
    originalGradedParabolic n c where
  toFun x := ⟨((x : originalGradedLevi n (F ∘ c)) :
    ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ), x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

/-- The relative Levi projection is the original fine projection restricted
to the actual relative parabolic. -/
def contentStagesLeviProjection : contentStagesParabolicLie n c F →ₗ⁅ℂ⁆ originalGradedLevi n c :=
  (originalGradedLeviProjection n c).comp (contentStagesParabolicLieMap n c F)

private def nestedLeviSection {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    (Q L L' : LieSubalgebra ℂ g) (h : L ≤ L') (hq : L ≤ Q) :
    L →ₗ⁅ℂ⁆ Q.comap L'.incl where
  toFun x := ⟨⟨x.val, h x.property⟩, hq x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

include hodd in
def contentStagesLeviSection : originalGradedLevi n c →ₗ⁅ℂ⁆ contentStagesParabolicLie n c F :=
  nestedLeviSection (originalGradedParabolic n c) (originalGradedLevi n c)
    (originalGradedLevi n (F ∘ c)) (originalGradedLevi_le_contentTransform n c F hodd)
    (originalGradedLevi_le_parabolic n c)

theorem contentStagesLeviProjection_section (x : originalGradedLevi n c) :
    contentStagesLeviProjection n c F (contentStagesLeviSection n c F hodd x) = x :=
  originalGradedLeviProjection_levis n c x

theorem contentStagesLeviProjection_kernel (x : contentStagesParabolicLie n c F) :
    contentStagesLeviProjection n c F x = 0 ↔
      ((x : originalGradedLevi n (F ∘ c)) : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) ∈
        originalGradedRadical n c :=
  originalGradedLeviProjection_kernel n c (contentStagesParabolicLieMap n c F x)

end ClassicalFPP.SectionFour
