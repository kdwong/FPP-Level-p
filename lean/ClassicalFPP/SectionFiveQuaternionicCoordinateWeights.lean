import ClassicalFPP.SectionFiveQuaternionicRootHalfSum

/-! Compact weights and evaluation on the original quaternionic Cartan parameters. -/

noncomputable section

set_option maxHeartbeats 500000
set_option autoImplicit false
set_option maxRecDepth 2048

open Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct BigOperators ComplexConjugate

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
local notation "Idx" => Fin p ⊕ Fin q
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "H" => quaternionicFullCartan ε hε
local notation "T" => originalQuaternionicCompactCartan p q
local notation "b" => originalQuaternionicCompactCartanBasis p q
local notation "E" => originalQuaternionicCartanEquiv p q

private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] g₀) := isKilling_complexification

/-- The compact weight specified by its values on the original coordinate basis. -/
def originalQuaternionicCoordinateWeight : (Idx → ℂ) ≃ₗ[ℂ] Module.Dual ℂ T :=
  (b).constr ℂ

theorem originalQuaternionicCoordinateWeight_coordinates (z : Idx → ℂ) :
    originalQuaternionicCompactWeightCoordinates p q (originalQuaternionicCoordinateWeight p q z) = z := by
  funext i
  change (b).constr ℂ z (b i) = z i
  exact Basis.constr_basis (b) ℂ z i

attribute [local irreducible] originalQuaternionicCoordinateWeight
  originalQuaternionicCompactCartanBasis originalQuaternionicCartanEquiv

theorem originalQuaternionicCompactWeight_eval_coordinates (ν : Module.Dual ℂ T) (Z : T) :
    ν Z = ∑ i : Idx, originalQuaternionicCompactWeightCoordinates p q ν i * (b).repr Z i := by
  have he := congrArg ν ((b).sum_repr Z)
  rw [map_sum] at he
  have hs : (∑ i : Idx, ν ((b).repr Z i • b i)) =
      ∑ i : Idx, originalQuaternionicCompactWeightCoordinates p q ν i * (b).repr Z i := by
    apply Finset.sum_congr rfl
    intro i _
    exact (ν.map_smul ((b).repr Z i) (b i)).trans (mul_comm _ _)
  exact he.symm.trans hs

theorem originalQuaternionicCompactCartanBasis_repr_parameter (a : Idx → ℝ) (i : Idx) :
    (b).repr ((E).symm (quaternionicFullCartanParameter ε hε a)) i = (a i : ℂ) := by
  have he := originalQuaternionicFullWeightBasis_parameter p q a i
  rw [originalQuaternionicFullWeightBasis, Basis.dualBasis_apply, Basis.map_repr] at he
  exact he

/-- Pairing with a real-coordinate weight is evaluation on the corresponding compact Cartan element. -/
theorem originalQuaternionicCoordinateForm_real_evaluation
    (a : Idx → ℝ) (ν : Module.Dual ℂ T) :
    originalQuaternionicCompactCoordinateForm p q
        (originalQuaternionicCoordinateWeight p q (fun i ↦ (a i : ℂ))) ν =
      (ν ((E).symm (quaternionicFullCartanParameter ε hε a))).re := by
  have he := originalQuaternionicCompactWeight_eval_coordinates p q ν
    ((E).symm (quaternionicFullCartanParameter ε hε a))
  simp only [originalQuaternionicCompactCartanBasis_repr_parameter] at he
  have hf := originalQuaternionicCompactCoordinateForm_apply p q
    (originalQuaternionicCoordinateWeight p q (fun i ↦ (a i : ℂ))) ν
  have hc := congrArg (fun z : Idx → ℂ ↦
    (star z ⬝ᵥ originalQuaternionicCompactWeightCoordinates p q ν).re)
      (originalQuaternionicCoordinateWeight_coordinates p q (fun i ↦ (a i : ℂ)))
  calc
    _ = (star (fun i ↦ (a i : ℂ)) ⬝ᵥ originalQuaternionicCompactWeightCoordinates p q ν).re :=
      hf.trans hc
    _ = (∑ i : Idx, originalQuaternionicCompactWeightCoordinates p q ν i * (a i : ℂ)).re := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
      apply congrArg Complex.re
      apply Finset.sum_congr rfl
      intro i _
      exact mul_comm _ _
    _ = _ := (congrArg Complex.re he).symm

/-- Pairing with the restriction of any full weight is evaluation on the original full parameter. -/
theorem originalQuaternionicCoordinateForm_full_evaluation
    (a : Idx → ℝ) (ν : Module.Dual ℂ H) :
    originalQuaternionicCompactCoordinateForm p q
        (originalQuaternionicCoordinateWeight p q (fun i ↦ (a i : ℂ)))
        (ν.comp (E).toLinearMap) =
      (ν (quaternionicFullCartanParameter ε hε a)).re := by
  rw [originalQuaternionicCoordinateForm_real_evaluation]
  change (ν ((E) ((E).symm (quaternionicFullCartanParameter ε hε a)))).re = _
  rw [(E).apply_symm_apply]

/-- The compact weight whose original coordinates are the contents. -/
def originalQuaternionicContentWeight (α : Weight p) (β : Weight q) : Module.Dual ℂ T :=
  originalQuaternionicCoordinateWeight p q (fun i ↦ (quaternionicContentCoordinates α β i : ℂ))

end ClassicalFPP.SectionFive
