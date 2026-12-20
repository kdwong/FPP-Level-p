import ClassicalFPP.SectionFourContentTransformInput
import ClassicalFPP.SectionFourSignedWeightRoots
import ClassicalFPP.SectionThreeGoodRangeRealization

/-! Standard root coordinates for the actual transformed-content parabolic. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable (μ : Fin n → ℤ) (hμ : Antitone μ) (F : ℝ → ℝ)
  (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x)
  (hs : F ∘ signedContent μ ≠ 0)
local notation "s" => F ∘ signedContent μ
local notation "Q" => contentTransformParabolic n μ hμ F hmono hodd hs
local notation "W" => Module.Dual ℂ (Q).C.h

/-- The original native weight basis with the actual parabolic Cartan as its type. -/
def contentTransformWeightBasis : Basis (Fin n) ℂ W := originalNativeFullWeightBasis n

theorem contentTransformWeightBasis_eval (i : Fin n) (H : (Q).C.h) :
    contentTransformWeightBasis n μ hμ F hmono hodd hs i H =
      originalNativeFullCartanCoordinates n H i :=
  originalNativeFullWeightBasis_eval n i H

/-- Every original radical root has standard classical coordinates in
a basis whose grading is one on the segment and zero elsewhere. -/
def contentTransformSegmentCoordinates
    (hvalues : ∀ i, s i = -1 ∨ s i = 0 ∨ s i = 1) (param : W) :
    SectionThree.ClassicalSegmentCoordinates (Q) param (Fin n) := by
  have hn : Nonempty (Fin n) := by
    by_contra hn
    apply hs
    funext i
    exact (hn ⟨i⟩).elim
  let i₀ := Classical.choice hn
  let b : Fin n → Bool := fun i ↦ decide (s i < 0)
  let e₀ := contentTransformWeightBasis n μ hμ F hmono hodd hs
  let e : Basis (Fin n) ℂ W := signedSymplecticWeightBasis e₀ b
  have he : Set.range (Q).C.rootSystem.root = symplecticCoordinateRoots e :=
    (originalNativeFull_rootSystem_range n).trans
      (symplecticCoordinateRoots_signedWeightBasis e₀ b).symm
  let B := normalizedSymplecticInvariantForm (Q).C.rootSystem (Q).C.rootSystem.toInvariantForm e he i₀
  exact
    { form := B
      basis := e
      scale := 1
      scale_ne := one_ne_zero
      gram := fun i j ↦ by
        change (normalizedSymplecticInvariantForm (Q).C.rootSystem
          (Q).C.rootSystem.toInvariantForm e he i₀).form (e i) (e j) = _
        rw [normalizedSymplecticInvariantForm_apply]
        simp [Basis.repr_self, Finsupp.single_apply, eq_comm]
      segment := {i | s i ≠ 0}
      grading := fun i ↦ by
        let Hs : (Q).C.h := originalNativeFullCartanParameter n s
        change signedSymplecticWeightBasis e₀ b i Hs = _
        rw [signedSymplecticWeightBasis_apply]
        have heval : e₀ i Hs = (s i : ℂ) :=
          (contentTransformWeightBasis_eval n μ hμ F hmono hodd hs i Hs).trans
            (congrFun (originalNativeFullCartanCoordinates_parameter n s) i)
        rcases hvalues i with hi | hi | hi
        all_goals
          simp only [Function.comp_apply] at hi
          norm_num [b, Function.comp_apply, hi, heval]
      roots := fun β ↦ by
        apply symplecticCoordinateRoot_isClassical e
        rw [← he]
        exact ⟨β, rfl⟩ }

/-- The coordinate sign is changed exactly on the negative part of the segment. -/
theorem contentTransformSegmentCoordinates_repr
    (hvalues : ∀ i, s i = -1 ∨ s i = 0 ∨ s i = 1) (param w : W) (i : Fin n) :
    (contentTransformSegmentCoordinates n μ hμ F hmono hodd hs hvalues param).basis.repr w i =
      if s i < 0 then -(contentTransformWeightBasis n μ hμ F hmono hodd hs).repr w i
        else (contentTransformWeightBasis n μ hμ F hmono hodd hs).repr w i := by
  change (signedSymplecticWeightBasis (contentTransformWeightBasis n μ hμ F hmono hodd hs)
    (fun i ↦ decide (s i < 0))).repr w i = _
  by_cases hi : F (signedContent μ i) < 0 <;>
    simp [signedSymplecticWeightBasis, Basis.repr_unitsSMul, hi]

end ClassicalFPP.SectionFour
