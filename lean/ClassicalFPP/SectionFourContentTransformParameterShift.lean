import ClassicalFPP.SectionFourContentTransformSelectedWeights
import ClassicalFPP.SectionFourContentLevelRhoCoefficient
import ClassicalFPP.SectionFourCoarseFullParameterShift

/-! The actual central parameter translation at one transformed signed level. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (F : ℝ → ℝ)
  (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x)
  (hs : F ∘ signedContent μ ≠ 0)
local notation "c" => F ∘ signedContent μ
local notation "Q" => contentTransformParabolic n μ hμ F hmono hodd hs
local notation "𝒞" => contentTransformBottomLayerCartan n μ hμ F hmono hodd hs
local notation "χ" => originalGradedCommonDeterminantCharacter n c
local notation "K" => pairCharacterCartanShift (Q) (χ)
local notation "ψ" => originalNativeCompactWeightCoordinates n
local notation "e" => (originalNativeCartanEquiv n).toLinearMap

theorem contentTransformCartan_includeCompact_eq : (𝒞).includeCompact = e := by
  apply LinearMap.ext
  intro T
  apply Subtype.ext
  exact ((𝒞).include_eq T).trans (originalNativeCartanEquiv_include n T).symm

/-- The actual nilradical half-sum has the claimed coefficient on
both chosen fibres; all exterior levels enter through their cardinalities. -/
theorem contentTransform_rhoU_level_coordinates (a : ℝ) (ha : 0 < a)
    (i : Fin n) (hi : |c i| = a) :
    ψ ((Q).rhoU.comp e) i = (gradingSign (c i) : ℂ) *
      ((n : ℂ) + 1 - (contentLevelDelta c a : ℂ)) := by
  refine (originalAdaptedGrading_rhoU_coordinates n μ hμ c hs
    (originalContentTransform_adapted n μ hμ F hmono hodd) i).trans ?_
  rcases (abs_eq (le_of_lt ha)).mp hi with hp | hn
  · have he := congrArg (fun x : ℝ ↦ (x : ℂ))
      (contentLevel_radical_half_positive c a ha i hp)
    push_cast at he
    rw [hp, gradingSign_of_pos ha, Int.cast_one, one_mul]
    simpa only [hp, Int.cast_add, Int.cast_sum] using he
  · have he := congrArg (fun x : ℝ ↦ (x : ℂ))
      (contentLevel_radical_half_negative c a ha i hn)
    push_cast at he
    rw [hn, gradingSign_of_neg (neg_neg_of_pos ha), Int.cast_neg, Int.cast_one, neg_one_mul]
    simpa only [hn, Int.cast_add, Int.cast_sum] using he

/-- The full determinant-shifted parameter differs from the ambient
parameter by the signed common translation at the chosen level. -/
theorem contentTransformFullParameter_affine_coordinates
    (lam : Module.Dual ℂ (Q).C.h) (a : ℝ) (ha : 0 < a)
    (i : Fin n) (hi : |c i| = a) :
    (originalNativeFullWeightBasis n).repr (lam + K) i =
      (originalNativeFullWeightBasis n).repr (lam + (Q).rhoU) i +
        (gradingSign (c i) : ℂ) * (contentLevelDelta c a : ℂ) := by
  have hK : (K).comp e = parabolicCharacterWeight (𝒞) (χ) :=
    (congrArg (fun f ↦ (K).comp f)
      (contentTransformCartan_includeCompact_eq n μ hμ F hmono hodd hs)).symm.trans
        (pairCharacterCartanShift_compact (𝒞) (χ))
  apply (originalNativeFullWeightBasis_repr_compact n (lam + K) i).trans
  apply Eq.trans ?_ (congrArg (fun z : ℂ ↦ z +
    (gradingSign (c i) : ℂ) * (contentLevelDelta c a : ℂ))
      (originalNativeFullWeightBasis_repr_compact n (lam + (Q).rhoU) i).symm)
  change ψ (lam.comp e) i + ψ ((K).comp e) i =
    (ψ (lam.comp e) i + ψ ((Q).rhoU.comp e) i) + _
  rw [hK, contentTransformDeterminantWeight_coordinates n μ hμ F hmono hodd hs (𝒞) i,
    contentTransform_rhoU_level_coordinates n μ hμ F hmono hodd hs a ha i hi]
  push_cast
  ring

variable (a : ℝ) (ha : 0 < a)
local notation "p" => (contentLevelIndexSet c a).card
local notation "q" => (contentLevelIndexSet c (-a)).card
local notation "m" => p + q
local notation "axes" => contentLocalProductAxes c a ha
local notation "σ" => contentLocalNativeHeightOrder c a ha μ hμ
local notation "E" => contentLocalNativeOrderedProductLieEquiv c a ha μ hμ
local notation "r" => contentLocalNativeOrderedCartan c a ha μ hμ

/-- In the actual native height order the contragredient sign makes
the same translation appear on every coordinate of the selected factor. -/
theorem contentTransformFullParameter_matrix_row
    (lam : Module.Dual ℂ (Q).C.h) (i : Fin m) :
    productMatrixParameterRow (Q) m (E) (r) rfl (lam + K) i =
      (compactFactorSigns p q ((σ) i) : ℂ) *
        (originalNativeFullWeightBasis n).repr (lam + (Q).rhoU)
          ((axes).symm (.inl ((σ) i))) + (contentLevelDelta c a : ℂ) := by
  have hgrade := congrFun (contentLocalProductAxes_factor_grading c a ha) ((σ) i)
  dsimp only [Function.comp_apply] at hgrade
  have habs : |c ((axes).symm (.inl ((σ) i)))| = a := by
    apply (congrArg abs hgrade).trans
    obtain ⟨j, hj⟩ := finSumFinEquiv.surjective ((σ) i)
    rw [← hj]
    cases j <;> simp [compactFactorSignedLevel, abs_of_pos ha]
  have hsign : (gradingSign (c ((axes).symm (.inl ((σ) i)))) : ℂ) =
      (compactFactorSigns p q ((σ) i) : ℂ) := by
    apply (congrArg (fun x : ℝ ↦ (gradingSign x : ℂ)) hgrade).trans
    obtain ⟨j, hj⟩ := finSumFinEquiv.surjective ((σ) i)
    rw [← hj]
    cases j <;> simp [compactFactorSignedLevel, compactFactorSigns,
      gradingSign_of_pos ha, gradingSign_of_neg (neg_neg_of_pos ha)]
  have hrow := originalNativeOrdered_parameter_row_coordinates c a ha μ hμ hs
    (originalContentTransform_adapted n μ hμ F hmono hodd) (lam + K) i
  apply hrow.trans
  apply (congrArg (fun z : ℂ ↦ (compactFactorSigns p q ((σ) i) : ℂ) * z)
    (contentTransformFullParameter_affine_coordinates n μ hμ F hmono hodd hs lam a ha _ habs)).trans
  rw [hsign, mul_add, ← mul_assoc]
  have hsquare : (compactFactorSigns p q ((σ) i) : ℂ) *
      (compactFactorSigns p q ((σ) i) : ℂ) = 1 := by
    exact_mod_cast compactFactorSigns_square p q ((σ) i)
  rw [hsquare, one_mul]

end ClassicalFPP.SectionFour
