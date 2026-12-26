import ClassicalFPP.SectionFiveQuaternionicCompactHermitianForm
import ClassicalFPP.SectionFiveQuaternionicRationalIrreducible
import ClassicalFPP.SectionFiveMinusculeHermitianCoefficient

/-! The Hermitian highest coefficient for the original rational compact types. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 150000

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ) (τ : CompactType (quaternionicCompactCoordinateAlgebra (n + 1)))
local notation "g" => LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ
local notation "h" => minusculeCartan (I := Fin (n + 1))
local notation "V" => (Fin τ.dim → ℂ)
local notation "E" => (Fin (n + 1) ⊕ Fin (n + 1) → ℂ)

private local instance actualTypeComodule :
    TauCeti.Comodule ℂ (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra (n + 1)) V := τ.action
private local instance actualTypeLieRingModule : LieRingModule g V :=
  LieRingModule.compLieHom V ((lieAction V).comp
    (quaternionicCompactDefiningLieEquiv (n + 1)).symm.toLieHom)
private local instance actualTypeLieModule : LieModule ℂ g V :=
  LieModule.compLieHom V ((lieAction V).comp
    (quaternionicCompactDefiningLieEquiv (n + 1)).symm.toLieHom)
private local instance actualDefiningLieRingModule : LieRingModule g E :=
  LieRingModule.compLieHom E minusculeDefiningLieHom
private local instance actualDefiningLieModule : LieModule ℂ g E :=
  LieModule.compLieHom E minusculeDefiningLieHom

/-- The reference form is constructed on the actual original compact type.
Every admissible signed shift has a highest tensor with its specified
nonzero Hermitian coefficient. The same reference form works for all shifts. -/
theorem originalCompactType_exists_hermitian_highest_tensors
    (μ : Weight (n + 1)) (hμ : Antitone μ) (v : V)
    (hv : IsHighestWeightVector h (minusculePositiveAlgebra n)
      (minusculeRowWeight (fun j ↦ (μ j : ℂ))) v) :
    ∃ p : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ, p.IsSymm ∧
      (∀ w : V, w ≠ 0 → 0 < (p w w).re) ∧
      (∀ X : g, ∀ u w : V, p ⁅X, u⁆ w = p u ⁅compactSymplecticAdjoint X, w⁆) ∧
      ∀ σ : Fin (n + 1) ⊕ Fin (n + 1),
        Antitone (minusculeShift μ σ) ∧ (∀ j, 0 ≤ minusculeShift μ σ j) →
        ∃ t : V ⊗[ℂ] E, IsHighestWeightVector h (minusculePositiveAlgebra n)
          (minusculeRowWeight (fun j ↦ (μ j : ℂ)) + minusculeSignedWeight σ) t ∧
          tensorDualHomLinearEquiv V E t (p v) = p v v • Pi.single σ 1 ∧ p v v ≠ 0 := by
  letI : LieModule.IsIrreducible ℂ g V := originalCompactType_symplecticIrreducible (n + 1) τ
  obtain ⟨p, hs, ha, hp⟩ := quaternionicCompact_exists_positive_adjoint_form (n + 1) τ.action
  have hadj : ∀ X : g, ∀ u w : V, p ⁅X, u⁆ w = p u ⁅compactSymplecticAdjoint X, w⁆ := ha
  have hnorm : p v v ≠ 0 := fun hz ↦ by
    have hnormpos := hp v hv.1
    rw [hz, Complex.zero_re] at hnormpos
    exact (lt_irrefl 0) hnormpos
  refine ⟨p, hs, hp, hadj, fun σ hσ ↦ ?_⟩
  obtain ⟨t, ht, hc⟩ := exists_minuscule_tensor_hermitian_coefficient μ hμ v hv p hadj σ hσ
  refine ⟨t, ?_, hc, hnorm⟩
  change IsHighestWeightVector h (minusculePositiveAlgebra n)
    (minusculeRowWeight (fun j ↦ (μ j : ℂ)) + minusculeSignedWeight σ) t at ht
  exact ht

end ClassicalFPP.SectionFive
