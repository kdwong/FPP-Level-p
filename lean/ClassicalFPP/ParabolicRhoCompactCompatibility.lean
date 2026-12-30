import ClassicalFPP.ExternalBottomLayer
import ClassicalFPP.OppositeInducedGrading
import ClassicalFPP.ParabolicRhoTrace
import ClassicalFPP.PolynomialCharacterTwist

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]

private theorem exists_radicalRoot : Nonempty Q.RadicalRoot := by
  classical
  let := Q.C.rootSystem.indexNeg
  by_contra! h
  have hbot : Q.oppositeRadical.toSubmodule = ⊥ := by
    simp only [oppositeRadical, positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
    apply le_antisymm _ bot_le
    refine iSup₂_le fun a ha ↦ ?_
    by_cases hz : rootSpace Q.C.h (a : Q.C.h → ℂ) = ⊥
    · simp only [hz, LieSubmodule.bot_toSubmodule, le_rfl]
    · let w : Weight ℂ Q.C.h (ℂ ⊗[ℝ] g₀) := ⟨a, hz⟩
      have hw : w.IsNonZero := by
        intro hw
        have he : a (-Q.grading) = 0 := congrFun hw (-Q.grading)
        simp [he] at ha
      let α : Q.C.h.root := ⟨w, by simpa [LieSubalgebra.root] using hw⟩
      have he : Q.C.rootSystem.root (-α) = -Q.C.rootSystem.root α :=
        Q.C.rootSystem.root_eq_neg_iff.mpr rfl
      apply (h.false ⟨-α, ?_⟩).elim
      change 0 < (Q.C.rootSystem.root (-α) Q.grading).re
      rw [he, LinearMap.neg_apply]
      change 0 < (-a Q.grading).re
      simpa only [map_neg] using ha
  have htop := (Q.isCompl_parabolic_oppositeRadical).sup_eq_top
  rw [hbot, sup_bot_eq] at htop
  exact Q.proper (LieSubalgebra.toSubmodule_injective (by simpa using htop))

/-- The nilradical half-sum is strictly positive on the parabolic grading element. -/
theorem rhoU_grading_real_pos : 0 < (Q.rhoU Q.grading).re := by
  classical
  obtain ⟨β⟩ := Q.exists_radicalRoot
  have hsum : 0 < ∑ α ∈ Finset.univ.filter (fun α : Q.C.h.root ↦ 0 < (α.1 Q.grading).re),
      (Q.C.rootSystem.root α Q.grading).re := by
    apply Finset.sum_pos'
    · intro α ha
      exact (Finset.mem_filter.mp ha).2.le
    · exact ⟨β.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, β.property⟩, β.property⟩
  unfold rhoU
  rw [LinearMap.smul_apply, smul_eq_mul,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num [Complex.ofReal_div],
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    LinearMap.sum_apply, Complex.re_sum]
  exact mul_pos (by norm_num) hsum

/-- A nonzero deformation by the nilradical half-sum changes the differential
of the compact Levi action. In particular the original compact coaction on a
nonzero coefficient cannot equip this deformed Lie module with a pair action. -/
theorem rhoU_twist_incompatible_with_fixed_compact_action
    {D : CompactWeightData P} (C : BottomLayerCartan D Q)
    (Z : Representations.{u} Q.leviPair) [Nontrivial Z.V] (t : ℂ) (ht : t ≠ 0) :
    ¬ (letI := Z.coaction
       ∀ X, characterTwistAt Z.V Z.action Q.leviRhoUCharacter t (Q.leviPair.inclusion X) =
         TauCeti.Comodule.coactComponent (tangentFunctional B X)) := by
  intro h
  let X := C.tangent C.compactGrading
  have hX : Q.leviPair.inclusion X = LieSubalgebra.inclusion Q.cartan_le_levi Q.grading := by
    apply Subtype.ext
    change (Q.leviPair.inclusion (C.tangent C.compactGrading) : ℂ ⊗[ℝ] g₀) = (Q.grading : ℂ ⊗[ℝ] g₀)
    rw [C.tangent_eq, ← C.include_eq, C.grading_eq]
  have hχ : Q.leviRhoUCharacter (Q.leviPair.inclusion X) ≠ 0 := by
    rw [hX, Q.leviRhoUCharacter_restrict]
    exact fun hz ↦ (ne_of_gt Q.rhoU_grading_real_pos) (congrArg Complex.re hz)
  obtain ⟨v, hv⟩ := exists_ne (0 : Z.V)
  have he := LinearMap.congr_fun ((h X).trans (Z.differential X).symm) v
  rw [characterTwistAt_apply] at he
  exact (smul_ne_zero (mul_ne_zero ht hχ) hv) (add_left_cancel (he.trans (add_zero _).symm))

end ClassicalFPP.ProperThetaStableParabolic
