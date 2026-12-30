import AlgebraicFPP.Symplectic.SplitNestedGrades
import AlgebraicFPP.Symplectic.SplitRetainedLowest

/-! Restriction of the determinant shift and the prescribed compact weight. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

namespace Retained
set_option maxRecDepth 4096


variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
  (F : ℝ → ℝ) (hm : Monotone F) (ho : ∀ x, F (-x) = -F x)
  (G : ℝ → ℝ) (gm : Monotone G) (go : ∀ x, G (-x) = -G x)
local notation "d" => F ∘ signedContent μ
local notation "c" => (G ∘ F) ∘ signedContent μ
local notation "cm" => gm.comp hm
local notation "co" => compose_odd F ho G go
local notation "r" => (contentLevelIndexSet c 0).card
local notation "k" => (nonzeroContentIndexSet c).card
local notation "ν" => retainedRow μ (G ∘ F)
local notation "hν" => retainedRow_antitone μ (G ∘ F) hμ
local notation "u" => F ∘ signedContent (ν)
local notation "a₀" => contentLevelIndex c 0
local notation "e" => zeroFirstProductAxes c
local notation "c₁" => c ∘ (e).symm ∘ Sum.inr
local notation "Pₑ" => originalGradedLeviPair k (c₁)
local notation "Lₑ" => originalGradedLevi k (c₁)
local notation "E" => zeroFactorProductLieEquiv c

include gm go in
theorem inside_lt_outside (i : Fin r) (j : Fin k) :
    |d ((e).symm (.inl i))| < |d ((e).symm (.inr j))| := by
  have h₀ : c ((e).symm (.inl i)) = 0 := congrFun (zeroFirstProductAxes_zero_grading c) i
  have h₁ : c ((e).symm (.inr j)) ≠ 0 := zeroContentProductAxes_nonzero c j
  by_contra! h
  have he := gm h
  rw [← oddMonotone_abs G gm go,← oddMonotone_abs G gm go] at he
  change |c ((e).symm (.inr j))| ≤ |c ((e).symm (.inl i))| at he
  rw [h₀,abs_zero] at he
  exact (abs_pos.mpr h₁).not_ge he

private theorem sign_add {x y : ℝ} (h : |x| < |y|) : gradingSign (x + y) = gradingSign y := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy] at h
    obtain ⟨hl,hu⟩ := abs_lt.mp h
    rw [gradingSign_of_pos (by linarith), gradingSign_of_pos (by linarith)]
  · rw [abs_of_nonpos hy] at h
    obtain ⟨hl,hu⟩ := abs_lt.mp h
    rw [gradingSign_of_neg (by linarith), gradingSign_of_neg (by linarith)]

include hμ hm ho gm go in
/-- The noncompact determinant weight on an inner axis is the sum
of the exterior determinant weight and the intrinsic weight. -/
theorem shift_sum (hfix : ∀ x, G x ≠ 0 → G x = x) (i : Fin r) :
    symplecticRadicalWeightCoefficient d ((a₀) i) =
      symplecticRadicalWeightCoefficient c ((a₀) i) +
        symplecticRadicalWeightCoefficient u i := by
  let a := zeroFirstProductAxes c
  have h₀ (i : Fin r) : c (a.symm (.inl i)) = 0 :=
    congrFun (zeroFirstProductAxes_zero_grading c) i
  have h₁ (i : Fin r) : d (a.symm (.inl i)) = u i :=
    (congrArg (d) (zeroFirstProductAxes_zero c i)).trans
      (inner_grading μ hμ F hm ho G gm go i)
  have h₂ (j : Fin k) : d (a.symm (.inr j)) = c (a.symm (.inr j)) :=
    (hfix _ (zeroContentProductAxes_nonzero c j)).symm
  have hsplit (z : Fin n → ℤ) : (∑ j, z j) =
      (∑ i : Fin r, z (a.symm (.inl i))) + (∑ j : Fin k, z (a.symm (.inr j))) := by
    rw [show (∑ j : Fin n, z j) = ∑ j : Fin r ⊕ Fin k, z (a.symm j) from
      Fintype.sum_equiv a _ _ (fun j ↦ by rw [Equiv.symm_apply_apply]), Fintype.sum_sum_type]
  have hme (j : Fin k) :
      gradingSign (d (a.symm (.inl i)) + d (a.symm (.inr j))) = gradingSign (c (a.symm (.inr j))) :=
    (sign_add (inside_lt_outside μ F G gm go i j)).trans (congrArg gradingSign (h₂ j))
  rw [← zeroFirstProductAxes_zero c i]
  unfold symplecticRadicalWeightCoefficient
  rw [hsplit (fun j ↦ gradingSign (d (a.symm (.inl i)) + d j)),
    hsplit (fun j ↦ gradingSign (c (a.symm (.inl i)) + c j))]
  change _ + gradingSign (d (a.symm (.inl i))) =
    (_ + gradingSign (c (a.symm (.inl i)))) + _
  simp only [hme]
  simp only [h₁, h₀, zero_add, gradingSign, lt_irrefl, if_false, Finset.sum_const_zero, add_zero]
  abel

variable (hd : (F ∘ signedContent μ) ≠ 0) (hc : ((G ∘ F) ∘ signedContent μ) ≠ 0)
local notation "R" => contentTransformParabolic n μ hμ F hm ho hd
local notation "Q" => contentTransformParabolic n μ hμ (G ∘ F) (cm) (co) hc
local notation "C" => contentTransformBottomLayerCartan n μ hμ F hm ho hd
local notation "B" => contentTransformBottomLayerCartan n μ hμ (G ∘ F) (cm) (co) hc
local notation "α" => originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ))
local notation "ωμ" => originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))
variable (hu : (F ∘ signedContent (retainedRow μ (G ∘ F))) ≠ 0) (hfix : ∀ x, G x ≠ 0 → G x = x)
local notation "U" => contentTransformParabolic r (ν) (hν) F hm ho hu
local notation "T" => contentTransformBottomLayerCartan r (ν) (hν) F hm ho hu
local notation "β" => originalNativeCompactWeight r (fun i ↦ (signedContent (ν) i : ℂ))
local notation "ων" => originalNativeCompactWeight r (fun i ↦ ((ν) i : ℂ))

include gm go hc hfix in
/-- The lowest weight of the selected inner inducing module is
the literal restriction of the ambient inducing weight. -/
theorem lowest_restriction {X : HC.{0} (splitSymplecticPresentation n).pair}
    {W : HC.{0} (splitSymplecticPresentation r).pair}
    (Z : ABPTV.CorrespondingLeviDatum (C) X (ωμ) (α))
    (J : ABPTV.CorrespondingLeviDatum (T) W (ων) (β)) (i : Fin r) :
    originalNativeCompactWeightCoordinates n Z.lowestWeight ((a₀) i) =
      originalNativeCompactWeightCoordinates r J.lowestWeight i := by
  have h := congrArg (fun w : (C).Weight ↦ originalNativeCompactWeightCoordinates n w ((a₀) i))
    (show (ωμ) = Z.lowestWeight + (C).noncompactShift from Z.weight_shift)
  have h' := congrArg (fun w : (T).Weight ↦ originalNativeCompactWeightCoordinates r w i)
    (show (ων) = J.lowestWeight + (T).noncompactShift from J.weight_shift)
  rw [originalNativeCompactWeight_coordinates, map_add, Pi.add_apply,
    contentTransform_noncompactShift_coordinates n μ hμ F hm ho hd (C),
    shift_sum μ hμ F hm ho G gm go hfix, symplecticRadicalWeightCoefficient_zero c _
      (contentLevelIndex_level c 0 i), gradingSign_sum_counts] at h
  rw [originalNativeCompactWeight_coordinates, map_add, Pi.add_apply,
    contentTransform_noncompactShift_coordinates r (ν) (hν) F hm ho hu (T)] at h'
  change ((μ ((a₀) i) - ((contentAboveCount c 0 : ℤ) - contentBelowCount c 0) : ℤ) : ℂ) =
    _ at h'
  push_cast at h h'
  rw [eq_sub_of_add_eq h.symm, eq_sub_of_add_eq h'.symm]
  ring

end Retained

end ClassicalFPP.SectionFour
