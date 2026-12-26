import ClassicalFPP.SectionFiveQuaternionicHermitianHighestTensor
import ClassicalFPP.SectionFiveQuaternionicDefiningHermitianForm
import ClassicalFPP.TensorHighestCoefficientProjection
import ClassicalFPP.CompactOrthogonality

/-! The actual nonzero Cartan projection of each admissible defining coefficient. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct InnerProductSpace ComplexConjugate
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

private local instance projectedTypeComodule :
    TauCeti.Comodule ℂ (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra (n + 1)) V := τ.action
private local instance projectedTypeLieRingModule : LieRingModule g V :=
  LieRingModule.compLieHom V ((lieAction V).comp
    (quaternionicCompactDefiningLieEquiv (n + 1)).symm.toLieHom)
private local instance projectedTypeLieModule : LieModule ℂ g V :=
  LieModule.compLieHom V ((lieAction V).comp
    (quaternionicCompactDefiningLieEquiv (n + 1)).symm.toLieHom)
private local instance projectedDefiningLieRingModule : LieRingModule g E :=
  LieRingModule.compLieHom E minusculeDefiningLieHom
private local instance projectedDefiningLieModule : LieModule ℂ g E :=
  LieModule.compLieHom E minusculeDefiningLieHom

/-- The original compact type has an actual irreducible Cartan summand
of every admissible signed weight, and an equivariant projection onto
that summand which detects the prescribed pure defining coefficient. -/
theorem originalCompactType_exists_detecting_highest_projection
    (μ : Weight (n + 1)) (hμ : Antitone μ) (v : V)
    (hv : IsHighestWeightVector h (minusculePositiveAlgebra n)
      (minusculeRowWeight (fun j ↦ (μ j : ℂ))) v)
    (σ : Fin (n + 1) ⊕ Fin (n + 1))
    (hσ : Antitone (minusculeShift μ σ) ∧ ∀ j, 0 ≤ minusculeShift μ σ j) :
    ∃ t : V ⊗[ℂ] E, IsHighestWeightVector h (minusculePositiveAlgebra n)
      (minusculeRowWeight (fun j ↦ (μ j : ℂ)) + minusculeSignedWeight σ) t ∧
      LieModule.IsIrreducible ℂ g (LieSubmodule.lieSpan ℂ g {t}) ∧
      ∃ q : V ⊗[ℂ] E →ₗ[ℂ] V ⊗[ℂ] E,
        q.range = (LieSubmodule.lieSpan ℂ g {t}).toSubmodule ∧
        (∀ w ∈ LieSubmodule.lieSpan ℂ g {t}, q w = w) ∧
        (∀ X : g, ∀ w : V ⊗[ℂ] E, q ⁅X, w⁆ = ⁅X, q w⁆) ∧
        q (v ⊗ₜ[ℂ] Pi.single σ 1) ≠ 0 := by
  obtain ⟨p, hps, hppos, hpadj, hshifts⟩ :=
    originalCompactType_exists_hermitian_highest_tensors n τ μ hμ v hv
  obtain ⟨t, ht, hcoeff, hnorm⟩ := hshifts σ hσ
  obtain ⟨pE, hEs, hEadj, hEpos⟩ := originalDefiningBlock_exists_positive_adjoint_form (n + 1)
  letI : InnerProductSpace.Core ℂ V := positiveHermitianCore p hps hppos
  letI : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  letI : SeminormedAddCommGroup V := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
  letI : InnerProductSpace ℂ V := InnerProductSpace.ofCore inferInstance
  letI : InnerProductSpace.Core ℂ E := positiveHermitianCore pE hEs hEpos
  letI : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  letI : SeminormedAddCommGroup E := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
  letI : InnerProductSpace ℂ E := InnerProductSpace.ofCore inferInstance
  have hadjV : ∀ X : g, ∀ u w : V, ⟪⁅X, u⁆, w⟫_ℂ = ⟪u, ⁅compactSymplecticAdjoint X, w⁆⟫_ℂ := hpadj
  have hadjE : ∀ X : g, ∀ u w : E, ⟪⁅X, u⁆, w⟫_ℂ = ⟪u, ⁅compactSymplecticAdjoint X, w⁆⟫_ℂ := hEadj
  have hc : tensorDualHomLinearEquiv V E t (innerₛₗ ℂ v) = p v v • Pi.single σ 1 := hcoeff
  obtain ⟨q, hqr, hqf, hql, hqn⟩ := exists_equivariant_tensor_projection_of_coefficient
    compactSymplecticAdjoint hadjV hadjE v (Pi.single σ 1) (minuscule_basis_ne_zero σ)
    (p v v) hnorm t hc
  exact ⟨t, ht, isIrreducible_lieSpan_symplectic_highest _ t ht, q, hqr, hqf, hql, hqn⟩

end ClassicalFPP.SectionFive
