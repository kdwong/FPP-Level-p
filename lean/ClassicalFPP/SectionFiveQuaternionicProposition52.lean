import ClassicalFPP.SectionFiveBlocks
import ClassicalFPP.SectionFiveQuaternionicResidualBottomCartan
import ClassicalFPP.SectionFiveQuaternionicResidualIdentity
import ClassicalFPP.SectionFiveQuaternionicRetainedLowest
import ClassicalFPP.SectionFiveQuaternionicCompactTypeExistence

/-! Proposition 5.2 for the original retained rows and normalized ordinary induction. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
  quaternionicResidualBottomLayerCartan

private local instance (p q : ℕ) :
    IsKilling ℝ (quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (p q : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))) :=
  isKilling_complexification
private local instance (p q : ℕ) : IsKilling ℂ (originalQuaternionicSymplecticCartanPair p q).k :=
  originalQuaternionicCompact_isKilling p q

set_option allowUnsafeReducibility true in
attribute [local reducible] quaternionicResidualOrdinaryStandardModule
set_option allowUnsafeReducibility true in
attribute [local irreducible] CartanPair.ordinaryMember OrdinaryInduction.NormalizedData.parameterFunctor
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

private theorem retained_lowest_uniform (s m : ℕ) (lam : Weight s)
    (hlam : Antitone lam) (hbound : ∀ i, lam i ≤ 2 * m + 1) :
      ∃ δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s),
        (originalQuaternionicCompactWeightData (s + m) s).IsHighestWeight δ
          (originalQuaternionicRowWeight (s + m) s (0 : Weight (s + m)) lam) ∧
        ∀ x : Fin s → ℝ,
          letI := δ.action
          let S := quaternionicResidualOrdinaryStandardModule s m lam x
          letI := S.coaction
          (originalQuaternionicCompactWeightData (s + m) s).IsLowest S.coaction δ ∧
            Module.finrank ℂ (Hom ℂ (ℂ ⊗[ℝ]
              quaternionicCompactProductCoordinateAlgebra (s + m) s)
              (Fin δ.dim → ℂ) S.V) = 1 := by
  refine (exists_originalQuaternionic_zero_left_highest_row
    (s + m) s (Nat.le_add_right s m) lam hlam).imp ?_
  exact fun δ hδ ↦ ⟨hδ, fun x ↦ quaternionicResidualOrdinaryStandardModule_lowest_multiplicity_one
    s m δ lam x hδ hlam hbound⟩

/-- The retained sites form complete content blocks and contain every
site of content at most one. Their first row is zero, the residual ranks
are $(a,s)$, and the actual residual determinant shift vanishes. The type
$(0^a\mid\lambda)$ exists and is lowest with multiplicity one in the
original standard module for every real exponent, with one type chosen
before all exponents. The case without exterior sites and all empty
factors are included. -/
theorem original_proposition52 {p q : ℕ} (α : Weight p) (β : Weight q)
    (hα : Antitone α) (hβ : Antitone β) (hab : zeroLength β ≤ zeroLength α) :
    let a := zeroLength α
    let s := retainedRank β a
    let m := a - s
    let lam := tailWeight β (retainedRank_bounds hβ hab).2.2
    tailWeight α (zeroLength_le α) = 0 ∧
      s + m = a ∧ Antitone lam ∧ (∀ j, lam j ≤ 2 * m + 1) ∧
      (∀ A ∈ sites α β, ∀ B ∈ sites α β, A ≤ 2 * a + 1 →
        content (sites α β) A = content (sites α β) B → B ≤ 2 * a + 1) ∧
      (∀ A ∈ sites α β, content (sites α β) A ≤ 1 → A ≤ 2 * a + 1) ∧
      (∀ (i : Fin p ⊕ Fin q)
          (hi : 2 * a + 1 < Sum.elim (site α) (site β) i)
          (T : (originalQuaternionicCompactWeightData p q).h),
        T ∈ quaternionicResidualCartanSpan α β →
          (quaternionicResidualBottomLayerCartan α β hα hβ i hi).noncompactShift T = 0) ∧
      ((∀ i : Fin p ⊕ Fin q, Sum.elim (site α) (site β) i ≤ 2 * a + 1) →
        quaternionicResidualRadical α β = ⊥) ∧
      ∃ δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s),
        (originalQuaternionicCompactWeightData (s + m) s).IsHighestWeight δ
          (originalQuaternionicRowWeight (s + m) s (0 : Weight (s + m)) lam) ∧
        ∀ x : Fin s → ℝ,
          letI := δ.action
          let S := quaternionicResidualOrdinaryStandardModule s m lam x
          letI := S.coaction
          (originalQuaternionicCompactWeightData (s + m) s).IsLowest S.coaction δ ∧
            Module.finrank ℂ (Hom ℂ (ℂ ⊗[ℝ]
              quaternionicCompactProductCoordinateAlgebra (s + m) s)
              (Fin δ.dim → ℂ) S.V) = 1 := by
  intro a s m lam
  have hb := retained_weight_bound hβ hab
  refine ⟨zero_tailWeight hα, Nat.add_sub_of_le (retainedRank_bounds hβ hab).2.1,
    hb.1, hb.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA B hB hcut he
    exact complete_content_blocks hα hβ hab hA hcut hB he
  · intro A hA hc
    exact content_le_one_retained hα hβ hab hA hc
  · intro i hi T hT
    exact quaternionicResidualBottomLayerCartan_shift_zero (p := p) (q := q)
      α β hα hβ i hi (T := T) hT
  · exact quaternionicResidualRadical_eq_bot α β
  · exact retained_lowest_uniform s m lam hb.1 hb.2

end ClassicalFPP.SectionFive
