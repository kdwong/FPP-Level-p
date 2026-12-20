import ClassicalFPP.SectionFourCentralCommonRootWords
import ClassicalFPP.SectionFourCentralOriginalCartanGeometry
import ClassicalFPP.CartanGradingEigenspaces
import ClassicalFPP.PositiveRootSubalgebraSigns
import ClassicalFPP.ParabolicConjugation

/-! The four-cross-root count for the actual central nilradical. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct BigOperators
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

namespace ClassicalFPP.SectionFour

private theorem positiveRootSubalgebra_eq_positive_eigenspaces
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H : h) :
    (positiveRootSubalgebra h H).toSubmodule =
      ⨆ t : ℂ, ⨆ (_ : 0 < t.re), (LieAlgebra.ad ℂ g H.val).eigenspace t := by
  apply le_antisymm
  · simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun alpha ↦ iSup_le fun ha ↦ ?_
    exact le_iSup_of_le (alpha H) (le_iSup_of_le ha
      (fun X hX ↦ Module.End.mem_eigenspace_iff.mpr
        (IsKilling.lie_eq_smul_of_mem_rootSpace hX H)))
  · exact iSup_le fun t ↦ iSup_le fun ht ↦ cartanGrading_positive_eigenspace_le h H t ht

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ} (hpos : 0 < s)
    (mu : Fin n → ℤ) (hmu : Antitone mu) (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "h" => centralCommonCartan s hs
local notation "z" => centralCommonCartanCoordinates s hs
local notation "Q" => originalContentParabolic n mu hmu
  (central_signedContent_ne_zero s hpos mu hlen hform)

/-- The actual content grading, regarded in the actual common Cartan. -/
def centralCommonContentGrading : h :=
  ⟨originalNativeParameterElement n (signedContent mu),
    centralNormalParameter_mem_commonCartan s hs mu hlen hform⟩

local notation "H" => centralCommonContentGrading s hs mu hlen hform

theorem centralCommonContentGrading_coordinates :
    (z) (H) = fun i ↦ (signedContent mu i : ℂ) := by
  exact centralCommonCartanCoordinates_parameter s hs (signedContent mu)
    (fun i ↦ by exact_mod_cast central_normal_content_paired_neg s hs mu hlen hform i)

/-- Positivity of a common-Cartan root means membership in the original
nilradical, without changing the theta-stable parabolic. -/
theorem centralCommon_radical_eq_positiveRootSubalgebra :
    (Q).u.toSubmodule = (positiveRootSubalgebra h (H)).toSubmodule := by
  rw [(Q).radical_eq_gradingPart, positiveRootSubalgebra_eq_positive_eigenspaces]
  rfl

theorem centralCommon_root_radical_iff
    (F : (h).root ≃ {v : Fin n → ℤ // v ∈ integerSymplecticRootSet n})
    (hF : ∀ (beta : (h).root) (T : h),
      beta.1 T = integerCoordinateFunctional (z) (F beta).val T)
    (beta : (h).root) :
    (rootSpace h (beta.1 : h → ℂ)).toSubmodule ≤ (Q).u.toSubmodule ↔
      0 < ∑ i, ((F beta).val i : ℝ) * signedContent mu i := by
  rw [centralCommon_radical_eq_positiveRootSubalgebra s hs hpos mu hmu hlen hform,
    rootSpace_le_positiveRootSubalgebra_iff, hF, integerCoordinateFunctional_apply,
    centralCommonContentGrading_coordinates]
  simp

/-- Exactly four actual nilradical roots per paired plane have odd
coefficient on a fixed residual axis. -/
theorem centralCommon_radical_residual_count
    (F : (h).root ≃ {v : Fin n → ℤ // v ∈ integerSymplecticRootSet n})
    (hF : ∀ (beta : (h).root) (T : h),
      beta.1 T = integerCoordinateFunctional (z) (F beta).val T)
    (ell : Fin n) (hell : s ≤ ell.val ∧ ell.val < n - s) :
    (Finset.univ.filter (fun beta : (h).root ↦ |(F beta).val ell| = 1 ∧
      (rootSpace h (beta.1 : h → ℂ)).toSubmodule ≤ (Q).u.toSubmodule)).card = 4 * s := by
  rw [← centralResidualRootSet_negative_sign_card s mu hlen hform ell hell]
  apply Finset.card_bij (fun beta _ ↦ (F beta).val)
  · intro beta hb
    obtain ⟨_, he, hr⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨(F beta).property, he,
      (centralCommon_root_radical_iff s hs hpos mu hmu hlen hform F hF beta).mp hr⟩
  · intro alpha _ beta _ he
    exact F.injective (Subtype.ext he)
  · intro v hv
    obtain ⟨hv, he, hg⟩ := Finset.mem_filter.mp hv
    let beta := F.symm ⟨v, hv⟩
    have hf : F beta = ⟨v, hv⟩ := F.apply_symm_apply _
    refine ⟨beta, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · simpa only [hf] using he
    · apply (centralCommon_root_radical_iff s hs hpos mu hmu hlen hform F hF beta).mpr
      simpa only [hf] using hg
    · exact congrArg Subtype.val hf

end ClassicalFPP.SectionFour
