import ClassicalFPP.SectionFiveQuaternionicLieCentralizer
import ClassicalFPP.SectionFiveQuaternionicCompatiblePositiveCartan
import ClassicalFPP.SectionFiveQuaternionicContentRootAlgebras

/-! The constant Siegel grading and its actual compact centralizer. -/

noncomputable section

set_option maxHeartbeats 600000
set_option maxRecDepth 2048
set_option autoImplicit false
set_option quotPrecheck false

open Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
local notation "Idx" => Fin p ⊕ Fin q
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "H" => quaternionicFullCartan ε hε
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "P" => originalQuaternionicSymplecticCartanPair p q

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ G := isKilling_complexification

/-- The full-Cartan element with all positive-half coordinates equal to one. -/
def quaternionicSiegelGrading : H := quaternionicFullCartanParameter ε hε (fun _ ↦ 1)

/-- The actual compact centralizer of the Siegel grading in the original group. -/
abbrev quaternionicSiegelCompactLeviCoordinateAlgebra : CommHopfAlgCat ℂ :=
  quaternionicLieCentralizerCoordinateAlgebra p q (quaternionicSiegelGrading p q).val

abbrev quaternionicSiegelCompactLeviRestriction :=
  quaternionicLieCentralizerRestriction p q (quaternionicSiegelGrading p q).val

abbrev quaternionicSiegelCompactLeviAmbientPair :=
  quaternionicLieCentralizerAmbientPair p q (quaternionicSiegelGrading p q).val

theorem quaternionicSiegelCompactLeviRestriction_kernel :
    RingHom.ker (quaternionicSiegelCompactLeviRestriction p q).hom.toAlgHom.toRingHom =
      rationalStabilizerIdeal (P).adjoint.coact (quaternionicSiegelGrading p q).val :=
  quaternionicLieCentralizerRestriction_kernel p q (quaternionicSiegelGrading p q).val

theorem quaternionicSiegelCompactLeviAmbientPair_fixes_grading :
    (quaternionicSiegelCompactLeviAmbientPair p q).adjoint.coact
        (quaternionicSiegelGrading p q).val =
      (quaternionicSiegelGrading p q).val ⊗ₜ[ℂ]
        (1 : quaternionicSiegelCompactLeviCoordinateAlgebra p q) :=
  quaternionicLieCentralizerAmbientPair_fixes p q (quaternionicSiegelGrading p q).val

/-- Every root nonnegative on a strictly positive parameter is nonnegative
on the constant Siegel grading. -/
theorem quaternionicPositiveParameter_nonnegative_implies_siegel
    (a : Idx → ℝ) (ha : ∀ i, 0 < a i) (γ : (H).root)
    (hγ : 0 ≤ (γ.val (quaternionicFullCartanParameter ε hε a)).re) :
    0 ≤ (γ.val (quaternionicSiegelGrading p q)).re := by
  have hx : γ.val.toLinear ∈ SectionFour.symplecticCoordinateRoots
      (originalQuaternionicFullWeightBasis p q) :=
    (originalQuaternionicFull_rootSystem_range p q) ▸ ⟨γ, rfl⟩
  obtain ⟨u, v, _, hr⟩ := hx
  have hs (d : Idx → ℝ) (s : Idx ⊕ Idx) :
      (SectionFour.signedCoordinateVector (originalQuaternionicFullWeightBasis p q) s
        (quaternionicFullCartanParameter ε hε d)).re = Sum.elim d (fun i ↦ -d i) s := by
    cases s <;> simp only [SectionFour.signedCoordinateVector, Sum.elim_inl, Sum.elim_inr,
      LinearMap.neg_apply, Complex.neg_re, originalQuaternionicFullWeightBasis_parameter,
      Complex.ofReal_re]
  have he (d : Idx → ℝ) :
      (γ.val (quaternionicFullCartanParameter ε hε d)).re =
        Sum.elim d (fun i ↦ -d i) u - Sum.elim d (fun i ↦ -d i) v := by
    have hh := congrArg Complex.re
      (LinearMap.congr_fun hr (quaternionicFullCartanParameter ε hε d))
    simpa only [LieModule.Weight.toLinear_apply, LinearMap.sub_apply, Complex.sub_re, hs] using hh
  change 0 ≤ (γ.val (quaternionicFullCartanParameter ε hε (fun _ ↦ 1))).re
  rw [he a] at hγ
  rw [he]
  rcases u with u | u <;> rcases v with v | v <;>
    simp only [Sum.elim_inl, Sum.elim_inr] at hγ ⊢
  · norm_num
  · norm_num
  · linarith [ha u, ha v]
  · norm_num

/-- The positive full system already chosen for the contents is adapted to the Siegel grading. -/
theorem quaternionicContentCompatiblePositiveCartan_siegel_adapted
    (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
    (γ : (quaternionicContentCompatiblePositiveCartan α β hα hβ).h.root)
    (hγ : (quaternionicContentCompatiblePositiveCartan α β hα hβ).rootBase.IsPos γ) :
    0 ≤ (γ.val (quaternionicSiegelGrading p q)).re :=
  quaternionicPositiveParameter_nonnegative_implies_siegel p q
    (quaternionicContentCoordinates α β) (quaternionicContentCoordinates_pos hα hβ) γ
    (quaternionicContentCompatiblePositiveCartan_adapted α β hα hβ γ hγ)

/-- The original content parabolic is contained in the parabolic of the constant Siegel grading. -/
theorem quaternionicContentParabolic_le_siegelGrading
    (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β) :
    quaternionicContentParabolic α β ≤ nonnegativeRootSubalgebra H (quaternionicSiegelGrading p q) := by
  change (quaternionicContentParabolic α β).toSubmodule ≤
    (nonnegativeRootSubalgebra H (quaternionicSiegelGrading p q)).toSubmodule
  rw [quaternionicContentParabolic_root_space, nonnegativeRootSubalgebra_root_space]
  refine sup_le le_sup_left (iSup_le fun γ ↦ iSup_le fun hγ ↦ ?_)
  exact le_sup_of_le_right (le_iSup_of_le γ (le_iSup_of_le
    (quaternionicPositiveParameter_nonnegative_implies_siegel p q
      (quaternionicContentCoordinates α β) (quaternionicContentCoordinates_pos hα hβ) γ hγ) le_rfl))

end ClassicalFPP.SectionFive
