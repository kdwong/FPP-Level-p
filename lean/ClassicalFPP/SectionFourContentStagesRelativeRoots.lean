import ClassicalFPP.SectionFourRelativeLowestTypeCorrespondence
import ClassicalFPP.SectionFourContentTransformStages
import ClassicalFPP.SectionFourGradedRhoTrace

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

private theorem rootSpace_le_nonnegative_iff {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [IsKilling ℂ g] (h : LieSubalgebra ℂ g)
    [h.IsCartanSubalgebra] (H : h) (β : h.root) :
    (rootSpace h (β.1 : h → ℂ)).toSubmodule ≤ (nonnegativeRootSubalgebra h H).toSubmodule ↔
      0 ≤ (β.1 H).re := by
  constructor
  · intro hle
    by_contra hn
    have hneg : 0 < (β.1 (-H)).re := by
      simpa only [map_neg, Complex.neg_re] using neg_pos.mpr (lt_of_not_ge hn)
    have hp : (rootSpace h (β.1 : h → ℂ)).toSubmodule ≤
        (positiveRootSubalgebra h (-H)).toSubmodule := by
      simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
      exact le_iSup_of_le β.1.toLinear (le_iSup_of_le hneg le_rfl)
    have hd : Disjoint (nonnegativeRootSubalgebra h H).toSubmodule
        (positiveRootSubalgebra h (-H)).toSubmodule := by
      simpa only [neg_neg] using (isCompl_positive_nonpositive_rootSubalgebra h (-H)).symm.disjoint
    have hz : (rootSpace h (β.1 : h → ℂ)).toSubmodule = ⊥ :=
      disjoint_self.mp (hd.mono hle hp)
    obtain ⟨x, hx, hxne⟩ := β.1.exists_ne_zero
    have hx' : x ∈ (rootSpace h (β.1 : h → ℂ)).toSubmodule := hx
    rw [hz, Submodule.mem_bot] at hx'
    exact hxne hx'
  · intro hβ
    simp only [nonnegativeRootSubalgebra, LieSubmodule.iSup_toSubmodule]
    exact le_iSup_of_le β.1.toLinear (le_iSup_of_le hβ le_rfl)

private def radicalHalfCoefficientFunction {n : ℕ} (c : Fin n → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (((∑ j, gradingSign (x - c j)) +
    (∑ j, gradingSign (x + c j)) + gradingSign x : ℤ) : ℝ)

private theorem radicalHalfCoefficientFunction_odd {n : ℕ} (c : Fin n → ℝ) (x : ℝ) :
    radicalHalfCoefficientFunction c (-x) = -radicalHalfCoefficientFunction c x := by
  have hsign (t : ℝ) : gradingSign (-t) = -gradingSign t := by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [gradingSign_of_neg ht, gradingSign_of_pos (neg_pos.mpr ht)]; norm_num
    · simp [gradingSign]
    · rw [gradingSign_of_pos ht, gradingSign_of_neg (neg_neg_of_pos ht)]
  have hm (j : Fin n) : -x - c j = -(x + c j) := by ring
  have hp (j : Fin n) : -x + c j = -(x - c j) := by ring
  simp only [radicalHalfCoefficientFunction, hm, hp, hsign, Finset.sum_neg_distrib,
    Int.cast_add, Int.cast_neg]
  ring

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

/-- The actual nilradical half-sum is orthogonal to every root of its
actual original Levi. The proof uses its full coordinate trace,
including all signed and zero content levels. -/
theorem originalAdaptedGrading_rhoU_leviRoot_orthogonal
    (μ : Fin n → ℤ) (hμ : Antitone μ) (c : Fin n → ℝ) (hc : c ≠ 0)
    (hadapt : ∀ α : (originalNativeFullCartan n).root,
      (originalLowestPositiveCartan n μ hμ).rootBase.IsPos α →
        0 ≤ (α.1 (originalNativeFullCartanParameter n c)).re)
    (β : (originalNativeFullCartan n).root)
    (hβ : (β.1 (originalNativeFullCartanParameter n c)).re = 0) :
    originalNativeCompactWeightForm n
      ((originalAdaptedGradingParabolic n μ hμ c hc hadapt).rhoU.comp
        (originalNativeCartanEquiv n).toLinearMap)
      (β.1.toLinear.comp (originalNativeCartanEquiv n).toLinearMap) = 0 := by
  have he : (originalAdaptedGradingParabolic n μ hμ c hc hadapt).rhoU.comp
        (originalNativeCartanEquiv n).toLinearMap =
      originalNativeCompactWeight n (fun i ↦ (radicalHalfCoefficientFunction c (c i) : ℂ)) := by
    apply originalNativeCompactWeightCoordinates_injective n
    ext i
    rw [originalAdaptedGrading_rhoU_coordinates, originalNativeCompactWeight_coordinates]
    simp only [radicalHalfCoefficientFunction, symplecticRadicalWeightCoefficient]
    push_cast
    ring
  rw [he, originalNativeCompactWeightForm_full_root]
  exact contentTransform_root_zero n c (radicalHalfCoefficientFunction c)
    (radicalHalfCoefficientFunction_odd c) β hβ

/-- The fine content parabolic is exactly the minimal lowest-type
parabolic inside each actual transformed Levi. Subtraction of the outer
nilradical half-sum leaves all of its Levi-root pairings unchanged. -/
theorem contentTransform_isRelativeLambdaAParabolic
    (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
    (F : ℝ → ℝ) (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x)
    (hs : F ∘ signedContent μ ≠ 0) :
    IsRelativeLambdaAParabolic
      (contentTransformNestedData n μ hμ hc F hmono hodd hs)
      (contentTransformBottomLayerCartan n μ hμ F hmono hodd hs)
      (@Sub.sub (Module.Dual ℂ (originalNativeCompactWeightData n).h) inferInstance
        (originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ)))
        ((contentTransformParabolic n μ hμ F hmono hodd hs).rhoU.comp
          (contentTransformBottomLayerCartan n μ hμ F hmono hodd hs).includeCompact)) := by
  intro β hβ
  let β₀ : (originalNativeFullCartan n).root := β
  have hβ₀ : (β₀.1 (originalNativeFullCartanParameter n (F ∘ signedContent μ))).re = 0 := hβ
  have hρ : originalNativeCompactWeightForm n
      ((contentTransformParabolic n μ hμ F hmono hodd hs).rhoU.comp
        (originalNativeCartanEquiv n).toLinearMap)
      (β₀.1.toLinear.comp (originalNativeCartanEquiv n).toLinearMap) = 0 :=
    originalAdaptedGrading_rhoU_leviRoot_orthogonal n μ hμ (F ∘ signedContent μ) hs
      (originalContentTransform_adapted n μ hμ F hmono hodd) β₀ hβ₀
  change 0 ≤ originalNativeCompactWeightForm n
      (originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ)) -
        (contentTransformParabolic n μ hμ F hmono hodd hs).rhoU.comp
          (originalNativeCartanEquiv n).toLinearMap)
      (β₀.1.toLinear.comp (originalNativeCartanEquiv n).toLinearMap) ↔
    (rootSpace (originalNativeFullCartan n) (β₀.1 : originalNativeFullCartan n → ℂ)).toSubmodule ≤
      (nonnegativeRootSubalgebra (originalNativeFullCartan n)
        (originalNativeFullCartanParameter n (signedContent μ))).toSubmodule
  rw [map_sub, LinearMap.sub_apply, hρ, sub_zero, originalNativeCompactWeightForm_full_root]
  exact (rootSpace_le_nonnegative_iff (originalNativeFullCartan n)
    (originalNativeFullCartanParameter n (signedContent μ)) β₀).symm

end ClassicalFPP.SectionFour
