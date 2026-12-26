import ClassicalFPP.SectionFiveQuaternionicResidualParabolic
import ClassicalFPP.SectionFiveQuaternionicCompatiblePositiveCartan

/-! A full positive Cartan adapted to the residual cutoff and the original compact roots. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace ClassicalFPP.SectionFive

variable {p q : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "h₀" => quaternionicFullCartan ε hε
local notation "T" => originalQuaternionicCompactCartan p q

private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] g₀) := isKilling_complexification

/-- The cutoff coordinates decrease in each original compact row and
are nonnegative, so the existing prescribed-positive-system theorem applies. -/
theorem quaternionicResidualGradingCoordinates_dominant
    (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β) :
    Antitone (fun i : Fin p ↦ quaternionicResidualRealGradingCoordinates α β (.inl i)) ∧
    Antitone (fun i : Fin q ↦ quaternionicResidualRealGradingCoordinates α β (.inr i)) ∧
    ∀ i, 0 ≤ quaternionicResidualRealGradingCoordinates α β i := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    by_cases he : i = j
    · subst j; exact le_refl _
    have hs := site_spacing hα (lt_of_le_of_ne hij he)
    dsimp only [quaternionicResidualRealGradingCoordinates, Sum.elim_inl]
    split_ifs <;> norm_num <;> omega
  · intro i j hij
    by_cases he : i = j
    · subst j; exact le_refl _
    have hs := site_spacing hβ (lt_of_le_of_ne hij he)
    dsimp only [quaternionicResidualRealGradingCoordinates, Sum.elim_inr]
    split_ifs <;> norm_num <;> omega
  · intro i
    dsimp only [quaternionicResidualRealGradingCoordinates]
    split_ifs <;> norm_num

theorem exists_quaternionicResidual_compatibleRegularElement
    (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β) :
    ∃ V : h₀, (∀ γ : (h₀).root, (γ.1 V).re ≠ 0) ∧
      (∀ γ : (h₀).root, 0 < (γ.1 V).re →
        0 ≤ (γ.1 (quaternionicFullCartanParameter ε hε
          (quaternionicResidualRealGradingCoordinates α β))).re) ∧
      ∀ γ : (T).root,
        0 < (γ.1 (originalQuaternionicStandardPositiveElement p q)).re →
          0 < (γ.1 ((originalQuaternionicCartanEquiv p q).symm V)).re :=
  exists_quaternionicParameter_compatibleRegularElement (p := p) (q := q)
    (quaternionicResidualRealGradingCoordinates α β)
    (quaternionicResidualGradingCoordinates_dominant α β hα hβ).1
    (quaternionicResidualGradingCoordinates_dominant α β hα hβ).2.1
    (quaternionicResidualGradingCoordinates_dominant α β hα hβ).2.2

/-- The full positive Cartan for the cutoff, compatible with the same
positive compact root system as the original quaternionic representation. -/
def quaternionicResidualCompatiblePositiveCartan
    (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β) :
    PositiveCartan (ℂ ⊗[ℝ] g₀) where
  h := h₀
  positiveElement := (exists_quaternionicResidual_compatibleRegularElement α β hα hβ).choose
  regular := (exists_quaternionicResidual_compatibleRegularElement α β hα hβ).choose_spec.1

theorem quaternionicResidualCompatiblePositiveCartan_adapted
    (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
    (γ : (quaternionicResidualCompatiblePositiveCartan α β hα hβ).h.root)
    (hγ : (quaternionicResidualCompatiblePositiveCartan α β hα hβ).rootBase.IsPos γ) :
    0 ≤ (γ.1 (quaternionicFullCartanParameter ε hε
      (quaternionicResidualRealGradingCoordinates α β))).re :=
  (exists_quaternionicResidual_compatibleRegularElement α β hα hβ).choose_spec.2.1 γ
    (((quaternionicResidualCompatiblePositiveCartan α β hα hβ).rootBase_isPos_iff γ).mp hγ)

theorem quaternionicResidualCompatiblePositiveCartan_compact_positive
    (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
    (γ : (T).root)
    (hγ : 0 < (γ.1 (originalQuaternionicStandardPositiveElement p q)).re) :
    0 < (γ.1 ((originalQuaternionicCartanEquiv p q).symm
      (quaternionicResidualCompatiblePositiveCartan α β hα hβ).positiveElement)).re :=
  (exists_quaternionicResidual_compatibleRegularElement α β hα hβ).choose_spec.2.2 γ hγ

end ClassicalFPP.SectionFive
