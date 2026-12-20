import ClassicalFPP.SectionFourCentralCutPositive
import ClassicalFPP.SectionFourGradedRhoTrace

/-! The fine nilradical half-sum on the central symplectic factor. -/

noncomputable section

set_option maxErrors 1
set_option Elab.async false

open LieAlgebra Langlands.RealCoveringGroups
open scoped BigOperators Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)

local notation "d" => signedContent μ
local notation "c" => centralContentValue ∘ signedContent μ
local notation "r" => (contentLevelIndexSet c 0).card
local notation "k" => (nonzeroContentIndexSet c).card
local notation "ν" => centralContentFactorWeight μ
local notation "e" => zeroContentProductAxes c
local notation "ax" => contentLevelIndex c 0

include hμ in
private theorem centralFineHalfSum_coordinates
    (g : Fin n → ℝ) (hc : ∀ j : Fin r, (signedContent ν) j = g (ax j))
    (houter : ∀ i : Fin k, 1 / 2 < |g ((e).symm (.inl i))|) (a : Fin r) :
    ((∑ j : Fin n, gradingSign (g (ax a) - g j)) +
      symplecticRadicalWeightCoefficient g (ax a)) =
    ((∑ j : Fin r, gradingSign (signedContent ν a - signedContent ν j)) +
      symplecticRadicalWeightCoefficient (signedContent ν) a) := by
  have ha : |g (ax a)| ≤ 1 / 2 := by
    rw [← hc a, centralContentFactor_signedContent μ hμ]
    have hm : ax a ∈ contentLevelIndexSet c 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, contentLevelIndex_level c 0 a⟩
    have hm' : ax a ∈ Finset.univ.filter (fun i ↦ |d i| ≤ 1 / 2) := by
      simpa only [centralContentValue_zero_set μ, centralIndices] using hm
    exact (Finset.mem_filter.mp hm').2
  let F (x y : ℝ) := gradingSign (x - y) + gradingSign (x + y)
  have hcancel (i : Fin k) : F (g (ax a)) (g ((e).symm (.inl i))) = 0 := by
    obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
    unfold F
    by_cases hp : (1 : ℝ) / 2 < g ((e).symm (.inl i))
    · rw [gradingSign_of_neg (by linarith), gradingSign_of_pos (by linarith)] <;> decide
    by_cases hn : g ((e).symm (.inl i)) < -((1 : ℝ) / 2)
    · rw [gradingSign_of_pos (by linarith), gradingSign_of_neg (by linarith)] <;> decide
    exact ((not_le_of_gt (houter i)) (abs_le.mpr ⟨by linarith, by linarith⟩)).elim
  simp only [symplecticRadicalWeightCoefficient, ← add_assoc, ← Finset.sum_add_distrib]
  change (∑ j, F (g (ax a)) (g j)) + gradingSign (g (ax a)) =
    (∑ j, F (signedContent ν a) (signedContent ν j)) + gradingSign (signedContent ν a)
  rw [hc a]
  congr 1
  rw [show (∑ j : Fin n, F (g (ax a)) (g j)) =
      (∑ j : Fin k ⊕ Fin r, F (g (ax a)) (g ((e).symm j))) from
    Fintype.sum_equiv (e) _ _ (fun i ↦ by rw [Equiv.symm_apply_apply])]
  rw [Fintype.sum_sum_type]
  simp only [hcancel, Finset.sum_const_zero, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  rw [zeroContentProductAxes_zero, hc j]

private theorem fineExterior_abs_gt_half (i : Fin k) : 1 / 2 < |d ((e).symm (.inl i))| := by
  have hzero (x : ℝ) (hx : |x| ≤ 1 / 2) : centralContentValue x = 0 := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp hx
    unfold centralContentValue
    rw [if_neg (not_lt.mpr h₂), if_neg (by linarith)]
  have hn := zeroContentProductAxes_nonzero c i
  by_contra! h
  exact hn (hzero _ h)

/-- Restriction of the ambient fine nilradical half-sum to the central
Cartan equals the half-sum of the intrinsic fine parabolic. The exterior
axes contribute zero in pairs. -/
theorem centralContentFactor_fine_rhoU
    (hf : signedContent μ ≠ 0) (h₀ : signedContent ν ≠ 0) :
    zeroFactorFullParameter c (originalContentParabolic n μ hμ hf).rhoU =
      (originalContentParabolic r ν (centralContentFactorWeight_antitone μ hμ) h₀).rhoU := by
  apply (originalNativeFullWeightBasis r).repr.injective
  ext a
  rw [zeroFactorFullParameter_coordinates, originalNativeFullWeightBasis_repr_compact,
    originalNativeFullWeightBasis_repr_compact]
  have h₁ := originalAdaptedGrading_rhoU_coordinates n μ hμ d hf
    (originalContentGrading_adapted n μ hμ) (ax a)
  have h₂ := originalAdaptedGrading_rhoU_coordinates r ν (centralContentFactorWeight_antitone μ hμ)
    (signedContent ν) h₀ (originalContentGrading_adapted r ν (centralContentFactorWeight_antitone μ hμ)) a
  exact h₁.trans ((congrArg (fun t : ℤ ↦ (1 / 2 : ℂ) * (t : ℂ))
    (centralFineHalfSum_coordinates μ hμ d
      (centralContentFactor_signedContent μ hμ) (fineExterior_abs_gt_half μ) a)).trans h₂.symm)

local notation "m" => centralContentIntermediateValue ∘ d

include hμ in
/-- The noncompact determinant shifts of the intermediate and coarse
parabolics differ by the intrinsic central noncompact determinant shift. -/
theorem centralContentIntermediate_noncompactShift_coefficients :
    (∀ i : Fin r, symplecticRadicalWeightCoefficient m ((zeroFirstProductAxes c).symm (.inl i)) =
      symplecticRadicalWeightCoefficient c ((zeroFirstProductAxes c).symm (.inl i)) +
        symplecticRadicalWeightCoefficient (signedContent ν) i) ∧
    (∀ j : Fin k, symplecticRadicalWeightCoefficient m ((zeroFirstProductAxes c).symm (.inr j)) =
      symplecticRadicalWeightCoefficient c ((zeroFirstProductAxes c).symm (.inr j))) := by
  let a := zeroFirstProductAxes c
  have hc (i : Fin r) : c (a.symm (.inl i)) = 0 :=
    congrFun (zeroFirstProductAxes_zero_grading c) i
  have hm (i : Fin r) : m (a.symm (.inl i)) = signedContent ν i :=
    congrFun (centralContentIntermediate_central μ hμ) i
  have hb (i : Fin r) : |m (a.symm (.inl i))| ≤ 1 / 2 := by
    have h := hc i
    change centralContentValue (d (a.symm (.inl i))) = 0 at h
    change |centralContentIntermediateValue (d (a.symm (.inl i)))| ≤ 1 / 2
    unfold centralContentValue centralContentIntermediateValue at *
    split_ifs at * <;> simp_all [abs_le] <;> linarith
  have he (j : Fin k) : m (a.symm (.inr j)) = c (a.symm (.inr j)) :=
    congrFun (centralContentIntermediate_exterior μ) j
  have hes (j : Fin k) : c (a.symm (.inr j)) = -1 ∨ c (a.symm (.inr j)) = 1 := by
    have hn : c (a.symm (.inr j)) ≠ 0 := zeroContentProductAxes_nonzero c j
    rcases centralContentValue_values (d (a.symm (.inr j))) with h | h | h
    · exact Or.inl h
    · exact (hn h).elim
    · exact Or.inr h
  have hsign {x y : ℝ} (hx : |x| ≤ 1 / 2) (hy : y = -1 ∨ y = 1) :
      gradingSign (x + y) = gradingSign y := by
    obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
    rcases hy with rfl | rfl
    · rw [gradingSign_of_neg (by linarith), gradingSign_of_neg (by norm_num)]
    · rw [gradingSign_of_pos (by linarith), gradingSign_of_pos (by norm_num)]
  have hsplit (z : Fin n → ℤ) : (∑ j, z j) =
      (∑ i : Fin r, z (a.symm (.inl i))) + (∑ j : Fin k, z (a.symm (.inr j))) := by
    rw [show (∑ j : Fin n, z j) = ∑ j : Fin r ⊕ Fin k, z (a.symm j) from
      Fintype.sum_equiv a _ _ (fun j ↦ by rw [Equiv.symm_apply_apply]), Fintype.sum_sum_type]
  constructor
  · intro i
    have hme (j : Fin k) :
        gradingSign (m (a.symm (.inl i)) + m (a.symm (.inr j))) = gradingSign (c (a.symm (.inr j))) := by
      rw [he, hsign (hb i) (hes j)]
    unfold symplecticRadicalWeightCoefficient
    rw [hsplit (fun j ↦ gradingSign (m (a.symm (.inl i)) + m j)),
      hsplit (fun j ↦ gradingSign (c (a.symm (.inl i)) + c j))]
    change _ + gradingSign (m (a.symm (.inl i))) =
      (_ + gradingSign (c (a.symm (.inl i)))) + _
    simp only [hme]
    simp only [hm, hc, zero_add, gradingSign, lt_irrefl, if_false, Finset.sum_const_zero, add_zero]
    abel
  · intro j
    have hmc (i : Fin r) :
        gradingSign (c (a.symm (.inr j)) + m (a.symm (.inl i))) = gradingSign (c (a.symm (.inr j))) := by
      rw [add_comm, hsign (hb i) (hes j)]
    unfold symplecticRadicalWeightCoefficient
    rw [hsplit (fun i ↦ gradingSign (m (a.symm (.inr j)) + m i)),
      hsplit (fun i ↦ gradingSign (c (a.symm (.inr j)) + c i))]
    change _ + gradingSign (m (a.symm (.inr j))) =
      _ + gradingSign (c (a.symm (.inr j)))
    simp only [he, hmc, hc, add_zero]

include hμ in
/-- The intermediate parabolic has the same restricted nilradical
half-sum on the central Cartan as the original fine parabolic. The
exterior axes have absolute intermediate grade one and their
contributions on the central Cartan cancel. -/
theorem centralContentIntermediate_rhoU
    (hm : m ≠ 0) (h₀ : signedContent ν ≠ 0) :
    zeroFactorFullParameter c
      (contentTransformParabolic n μ hμ centralContentIntermediateValue
        centralContentIntermediateValue_monotone centralContentIntermediateValue_odd hm).rhoU =
      (originalContentParabolic r ν (centralContentFactorWeight_antitone μ hμ) h₀).rhoU := by
  apply (originalNativeFullWeightBasis r).repr.injective
  ext a
  rw [zeroFactorFullParameter_coordinates, originalNativeFullWeightBasis_repr_compact,
    originalNativeFullWeightBasis_repr_compact]
  have h₁ := originalAdaptedGrading_rhoU_coordinates n μ hμ m hm
    (originalContentTransform_adapted n μ hμ centralContentIntermediateValue
      centralContentIntermediateValue_monotone centralContentIntermediateValue_odd) (ax a)
  have h₂ := originalAdaptedGrading_rhoU_coordinates r ν (centralContentFactorWeight_antitone μ hμ)
    (signedContent ν) h₀ (originalContentGrading_adapted r ν (centralContentFactorWeight_antitone μ hμ)) a
  have hc (i : Fin r) : signedContent ν i = m (ax i) := by
    rw [← zeroContentProductAxes_zero c i]
    exact (congrFun (centralContentIntermediate_central μ hμ) i).symm
  have he (i : Fin k) : 1 / 2 < |m ((e).symm (.inl i))| := by
    have h := congrFun (centralContentIntermediate_exterior μ) i
    change m ((e).symm (.inl i)) = c ((e).symm (.inl i)) at h
    rw [h]
    have hn := zeroContentProductAxes_nonzero c i
    rcases centralContentValue_values (d ((e).symm (.inl i))) with h | h | h
    · change c ((e).symm (.inl i)) = -1 at h
      rw [h]
      norm_num
    · exact False.elim (hn h)
    · change c ((e).symm (.inl i)) = 1 at h
      rw [h]
      norm_num
  exact h₁.trans ((congrArg (fun t : ℤ ↦ (1 / 2 : ℂ) * (t : ℂ))
    (centralFineHalfSum_coordinates μ hμ m hc he a)).trans h₂.symm)

include hμ in
/-- The normalized parameter shift from the original fine parabolic
to the intermediate parabolic restricts to zero on the central
Cartan. -/
theorem centralContentIntermediate_parameter_restriction
    (hf : signedContent μ ≠ 0) (hm : m ≠ 0) (h₀ : signedContent ν ≠ 0)
    (lam : Module.Dual ℂ (originalNativeFullCartan n)) :
    zeroFactorFullParameter c
        (lam + (show Module.Dual ℂ (originalNativeFullCartan n) from
          (originalContentParabolic n μ hμ hf).rhoU) -
          (show Module.Dual ℂ (originalNativeFullCartan n) from
            (contentTransformParabolic n μ hμ centralContentIntermediateValue
              centralContentIntermediateValue_monotone centralContentIntermediateValue_odd hm).rhoU)) =
      zeroFactorFullParameter c lam := by
  calc
    _ = zeroFactorFullParameter c lam +
        zeroFactorFullParameter c (originalContentParabolic n μ hμ hf).rhoU -
        zeroFactorFullParameter c
          (contentTransformParabolic n μ hμ centralContentIntermediateValue
            centralContentIntermediateValue_monotone centralContentIntermediateValue_odd hm).rhoU := by
      simp only [zeroFactorFullParameter, LinearMap.add_comp, LinearMap.sub_comp]
    _ = _ := by
      rw [centralContentFactor_fine_rhoU μ hμ hf h₀,
        centralContentIntermediate_rhoU μ hμ hm h₀, add_sub_cancel_right]

/-- If the fine ambient normalized parameter is restricted to the
central factor, restoring the intrinsic half-sum retains the ambient
bound on the half-content axes. -/
theorem centralContentFactor_half_restored_bound
    (hf : signedContent μ ≠ 0) (h₀ : signedContent ν ≠ 0)
    (lam : Module.Dual ℂ (originalNativeFullCartan n)) {ℓ : ℝ}
    (hlam : ∀ i, |d i| = 1 / 2 →
      |((originalNativeFullWeightBasis n).repr
        (lam + (show Module.Dual ℂ (originalNativeFullCartan n) from
          (originalContentParabolic n μ hμ hf).rhoU)) i).re| ≤ ℓ)
    (a : Fin r) (ha : |signedContent ν a| = 1 / 2) :
    |((originalNativeFullWeightBasis r).repr
      (zeroFactorFullParameter c lam + (show Module.Dual ℂ (originalNativeFullCartan r) from
        (originalContentParabolic r ν (centralContentFactorWeight_antitone μ hμ) h₀).rhoU)) a).re|
      ≤ ℓ := by
  rw [← centralContentFactor_fine_rhoU μ hμ hf h₀]
  have h := centralContentFactor_half_coordinates_bound μ hμ
    (lam + (show Module.Dual ℂ (originalNativeFullCartan n) from
          (originalContentParabolic n μ hμ hf).rhoU)) hlam a ha
  simpa only [zeroFactorFullParameter, LinearMap.add_comp] using h

end ClassicalFPP.SectionFour
