import AlgebraicFPP.Symplectic.MatrixProjectionChoice
import AlgebraicFPP.Symplectic.SplitSignedFibre
import AlgebraicFPP.Symplectic.SplitMatchLevels
import ClassicalFPP.SectionFourContentTransformParameterShift
import ClassicalFPP.SectionFourPairCharacterInfinitesimalShift
import ClassicalFPP.SectionFourMatrixParameterPermutation
import ClassicalFPP.SectionFourOriginalNativeOrderedParameter

/-! The central character of a nonzero Levi module determines the restored
signed coordinates, with multiplicity, on every nonzero content level. -/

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


open RealFineSupport

variable (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (F : ℝ → ℝ)
  (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x)
  (hs : F ∘ signedContent μ ≠ 0)
local notation "c" => F ∘ signedContent μ
local notation "Q" => contentTransformParabolic n μ hμ F hmono hodd hs
local notation "χ" => originalGradedCommonDeterminantCharacter n c
local notation "b" => originalNativeFullWeightBasis n
local notation "δ" => contentLevelDelta c a

theorem signed_character
    (Z : Representations (Q).leviPair) (v : Z.V) (hv : v ≠ 0)
    (ξ ψ : Module.Dual ℂ (Q).C.h)
    (hξ : (Q).HasLeviInfinitesimalCharacter Z ξ)
    (hψ : (Q).HasLeviInfinitesimalCharacter Z ψ) :
    (Finset.univ.filter fun i ↦ c i ≠ 0).val.map
      (signedPair c (fun i ↦ ((b).repr (ξ + (Q).rhoU) i).re)) =
    (Finset.univ.filter fun i ↦ c i ≠ 0).val.map
      (signedPair c (fun i ↦ ((b).repr (ψ + (Q).rhoU) i).re)) := by
  apply equal_of_fibres c
  intro a ha
  let m := (contentLevelIndexSet c a).card + (contentLevelIndexSet c (-a)).card
  let ord := contentLocalNativeHeightOrder c a ha μ hμ
  let Z₁ := pairCharacterTwist χ Z
  have had := originalContentTransform_adapted n μ hμ F hmono hodd
  obtain ⟨π, hπ, h₁⟩ := originalNativeOrdered_selected_parameter c a ha μ hμ hs had
    Z₁ (ξ + pairCharacterCartanShift (Q) (χ))
    (pairCharacterTwist_hasLeviInfinitesimalCharacter (Q) (χ) Z ξ hξ)
  obtain ⟨π', hπ', h₂⟩ := originalNativeOrdered_selected_parameter c a ha μ hμ hs had
    Z₁ (ψ + pairCharacterCartanShift (Q) (χ))
    (pairCharacterTwist_hasLeviInfinitesimalCharacter (Q) (χ) Z ψ hψ)
  rw [matrixShiftedCartanCharacter_eq m π' π hπ' hπ] at h₂
  obtain ⟨σ, hσ⟩ := matrixShifted_parameter_permutation m _ v hv _ _ π hπ h₁ h₂
  rw [signedPair_reindex c a ha (fun i ↦ (b).repr (ξ + (Q).rhoU) i) (σ.trans ord),
      signedPair_reindex c a ha (fun i ↦ (b).repr (ψ + (Q).rhoU) i) ord]
  refine Multiset.map_congr rfl fun i _ ↦ ?_
  have hx := contentTransformFullParameter_matrix_row n μ hμ F hmono hodd hs a ha ξ (σ i)
  have hy := contentTransformFullParameter_matrix_row n μ hμ F hmono hodd hs a ha ψ i
  have hi := hx.symm.trans ((hσ i).trans hy)
  exact congrArg (fun z : ℂ ↦ (a,z.re)) (add_right_cancel hi)

end Retained

end ClassicalFPP.SectionFour
