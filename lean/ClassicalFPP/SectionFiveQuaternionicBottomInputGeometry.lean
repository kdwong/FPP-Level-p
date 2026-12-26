import ClassicalFPP.SectionFiveQuaternionicCoordinateWeights
import ClassicalFPP.SectionFiveQuaternionicBottomCartan
import ClassicalFPP.SectionFiveQuaternionicRealWeights
import ClassicalFPP.SectionFiveQuaternionicShiftedWeight

/-! The actual content weight and its root-parabolic containment. -/

noncomputable section

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option autoImplicit false
set_option quotPrecheck false

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable {p q : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "H" => quaternionicFullCartan ε hε

private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] g₀) := isKilling_complexification
private local instance : IsKilling ℂ (originalQuaternionicSymplecticCartanPair p q).k :=
  originalQuaternionicCompact_isKilling p q

/-- The actual content weight satisfies the parabolic-containment hypothesis of Theorem 2.3. -/
theorem quaternionicContentBottomCartan_contains
    (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
    (i₀ : Fin p ⊕ Fin q) :
    (quaternionicContentBottomLayerCartan α β hα hβ i₀).ContainsLambdaAParabolic
      (originalQuaternionicContentWeight p q α β) := by
  intro γ hγ
  change 0 ≤ (γ.val (quaternionicFullCartanParameter ε hε
    (quaternionicContentCoordinates α β))).re
  change 0 ≤ originalQuaternionicCompactCoordinateForm p q
    (originalQuaternionicCoordinateWeight p q
      (fun i ↦ (quaternionicContentCoordinates α β i : ℂ)))
    (γ.val.toLinear.comp (originalQuaternionicCartanEquiv p q).toLinearMap) at hγ
  have he := originalQuaternionicCoordinateForm_full_evaluation p q
    (quaternionicContentCoordinates α β) γ.val.toLinear
  have hh : 0 ≤ ((γ.val.toLinear : Module.Dual ℂ H)
      (quaternionicFullCartanParameter ε hε (quaternionicContentCoordinates α β))).re :=
    he ▸ hγ
  change 0 ≤ (γ.val (quaternionicFullCartanParameter ε hε
    (quaternionicContentCoordinates α β))).re at hh
  exact hh

/-- A real coordinate parameter nonnegative on all chosen positive roots
defines a dominant weight for the actual bottom-layer Cartan. -/
theorem quaternionicContentBottomCartan_parameter_dominant
    (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
    (i₀ : Fin p ⊕ Fin q) (a : Fin p ⊕ Fin q → ℝ)
    (ha : ∀ γ : (quaternionicContentCompatiblePositiveCartan α β hα hβ).h.root,
      (quaternionicContentCompatiblePositiveCartan α β hα hβ).rootBase.IsPos γ →
        0 ≤ (γ.val (quaternionicFullCartanParameter ε hε a)).re) :
    (quaternionicContentBottomLayerCartan α β hα hβ i₀).Dominant (fun _ ↦ True)
      (originalQuaternionicCoordinateWeight p q (fun i ↦ (a i : ℂ))) := by
  refine ⟨originalQuaternionicCoordinateWeight_real p q a, ?_⟩
  intro γ _ hγ
  change 0 ≤ originalQuaternionicCompactCoordinateForm p q
    (originalQuaternionicCoordinateWeight p q (fun i ↦ (a i : ℂ)))
    (γ.val.toLinear.comp (originalQuaternionicCartanEquiv p q).toLinearMap)
  have he := originalQuaternionicCoordinateForm_full_evaluation p q a γ.val.toLinear
  exact he.symm ▸ ha γ hγ

/-- The content weight is dominant for the actual chosen full positive roots. -/
theorem quaternionicContentBottomCartan_content_dominant
    (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
    (i₀ : Fin p ⊕ Fin q) :
    (quaternionicContentBottomLayerCartan α β hα hβ i₀).Dominant (fun _ ↦ True)
      (originalQuaternionicContentWeight p q α β) :=
  quaternionicContentBottomCartan_parameter_dominant α β hα hβ i₀
    (quaternionicContentCoordinates α β)
    (quaternionicContentCompatiblePositiveCartan_adapted α β hα hβ)

/-- The original row weight plus twice compact rho is dominant for the
full positive system used in the bottom-layer construction. -/
theorem quaternionicContentBottomCartan_shifted_dominant
    (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
    (i₀ : Fin p ⊕ Fin q) :
    (quaternionicContentBottomLayerCartan α β hα hβ i₀).Dominant (fun _ ↦ True)
      (originalQuaternionicRowWeight p q α β +
        2 • (originalQuaternionicCompactWeightData p q).rho) := by
  have hd := quaternionicContentBottomCartan_parameter_dominant α β hα hβ i₀
    (quaternionicSiteCoordinates α β)
    (quaternionicContentCompatiblePositiveCartan_sites α β hα hβ)
  exact (originalQuaternionicRowWeight_add_two_rho p q α β).symm ▸ hd

end ClassicalFPP.SectionFive
