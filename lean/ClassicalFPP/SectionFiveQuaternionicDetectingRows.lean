import ClassicalFPP.SectionFiveQuaternionicHighestProjection
import ClassicalFPP.SectionFiveMinusculeCoefficientPropagation
import ClassicalFPP.SectionFiveQuaternionicDeformationRows

/-! The actual Cartan summands detecting all moving coordinates of a fixed compact degree. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 200000

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ) (τ : CompactType (quaternionicCompactCoordinateAlgebra (n + 1)))
local notation "g" => LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ
local notation "h" => minusculeCartan (I := Fin (n + 1))
local notation "V" => (Fin τ.dim → ℂ)
local notation "E" => (Fin (n + 1) ⊕ Fin (n + 1) → ℂ)

private local instance detectingTypeComodule :
    TauCeti.Comodule ℂ (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra (n + 1)) V := τ.action
private local instance detectingTypeLieRingModule : LieRingModule g V :=
  LieRingModule.compLieHom V ((lieAction V).comp
    (quaternionicCompactDefiningLieEquiv (n + 1)).symm.toLieHom)
private local instance detectingTypeLieModule : LieModule ℂ g V :=
  LieModule.compLieHom V ((lieAction V).comp
    (quaternionicCompactDefiningLieEquiv (n + 1)).symm.toLieHom)
private local instance detectingDefiningLieRingModule : LieRingModule g E :=
  LieRingModule.compLieHom E minusculeDefiningLieHom
private local instance detectingDefiningLieModule : LieModule ℂ g E :=
  LieModule.compLieHom E minusculeDefiningLieHom

/-- Raising the first zero gives one actual irreducible Cartan summand
whose projection detects every zero-degree coordinate. -/
theorem originalCompactType_exists_zero_row_detector
    (μ : Weight (n + 1)) (hμ : Antitone μ) (v : V)
    (hv : IsHighestWeightVector h (minusculePositiveAlgebra n)
      (minusculeRowWeight (fun j ↦ (μ j : ℂ))) v)
    (hz : ∃ i, μ i = 0) :
    ∃ R : Fin (n + 1), μ R = 0 ∧ (∀ j, j < R → μ j ≠ 0) ∧
      ∃ t : V ⊗[ℂ] E, IsHighestWeightVector h (minusculePositiveAlgebra n)
        (minusculeRowWeight (fun j ↦ (μ j : ℂ)) + minusculeSignedWeight (.inl R)) t ∧
        LieModule.IsIrreducible ℂ g (LieSubmodule.lieSpan ℂ g {t}) ∧
        ∃ q : V ⊗[ℂ] E →ₗ[ℂ] V ⊗[ℂ] E,
          q.range = (LieSubmodule.lieSpan ℂ g {t}).toSubmodule ∧
          (∀ w ∈ LieSubmodule.lieSpan ℂ g {t}, q w = w) ∧
          (∀ X : g, ∀ w : V ⊗[ℂ] E, q ⁅X, w⁆ = ⁅X, q w⁆) ∧
          ∀ i, μ i = 0 → q (v ⊗ₜ[ℂ] Pi.single (.inl i) 1) ≠ 0 := by
  obtain ⟨R, hR, hfirst⟩ := quaternionic_exists_first_zero μ hz
  obtain ⟨t, ht, hirr, q, hqr, hqf, hql, hqn⟩ :=
    originalCompactType_exists_detecting_highest_projection n τ μ hμ v hv (.inl R)
      (quaternionic_raise_first_zero_admissible μ hμ R hR hfirst)
  refine ⟨R, hR, hfirst, t, ht, hirr, q, hqr, hqf, hql, ?_⟩
  intro i hi
  exact minuscule_positive_coefficient_nonzero_of_le _ v hv q hql R hqn i
    (le_of_not_gt (fun hlt ↦ hfirst i hlt hi))

/-- Lowering the last one gives one actual irreducible Cartan summand
whose projection detects every degree-one coordinate. -/
theorem originalCompactType_exists_one_row_detector
    (μ : Weight (n + 1)) (hμ : Antitone μ) (v : V)
    (hv : IsHighestWeightVector h (minusculePositiveAlgebra n)
      (minusculeRowWeight (fun j ↦ (μ j : ℂ))) v)
    (hone : ∃ i, μ i = 1) :
    ∃ R : Fin (n + 1), μ R = 1 ∧ (∀ j, R < j → μ j ≠ 1) ∧
      ∃ t : V ⊗[ℂ] E, IsHighestWeightVector h (minusculePositiveAlgebra n)
        (minusculeRowWeight (fun j ↦ (μ j : ℂ)) + minusculeSignedWeight (.inr R)) t ∧
        LieModule.IsIrreducible ℂ g (LieSubmodule.lieSpan ℂ g {t}) ∧
        ∃ q : V ⊗[ℂ] E →ₗ[ℂ] V ⊗[ℂ] E,
          q.range = (LieSubmodule.lieSpan ℂ g {t}).toSubmodule ∧
          (∀ w ∈ LieSubmodule.lieSpan ℂ g {t}, q w = w) ∧
          (∀ X : g, ∀ w : V ⊗[ℂ] E, q ⁅X, w⁆ = ⁅X, q w⁆) ∧
          ∀ i, μ i = 1 → q (v ⊗ₜ[ℂ] Pi.single (.inr i) 1) ≠ 0 := by
  obtain ⟨R, hR, hlast⟩ := quaternionic_exists_last_one μ hone
  obtain ⟨t, ht, hirr, q, hqr, hqf, hql, hqn⟩ :=
    originalCompactType_exists_detecting_highest_projection n τ μ hμ v hv (.inr R)
      (quaternionic_lower_last_one_admissible μ hμ R hR hlast)
  refine ⟨R, hR, hlast, t, ht, hirr, q, hqr, hqf, hql, ?_⟩
  intro i hi
  exact minuscule_negative_coefficient_nonzero_of_le _ v hv q hql R hqn i
    (le_of_not_gt (fun hlt ↦ hlast i hlt hi))

end ClassicalFPP.SectionFive
