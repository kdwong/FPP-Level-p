import SharedGK.Modules.Basic
import ClassicalFPP.SectionFiveQuaternionicDetectedLocalTypes
import ClassicalFPP.SectionFiveExchangeComplementWeightSpace

/-! The two-coordinate detection criterion in matrix coordinates. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped Classical TensorProduct DirectSum BigOperators
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 715000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing

variable (p q : ℕ)
  (τ : CompactType (quaternionicCompactCoordinateAlgebra (p + 1)))
  (η : CompactType (quaternionicCompactCoordinateAlgebra (q + 1)))
local notation "g₁" => LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ
local notation "g₂" => LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ
local notation "U₁" => (Fin τ.dim → ℂ)
local notation "U₂" => (Fin η.dim → ℂ)
private local instance actualPositiveRing : LieRingModule g₁ U₁ := LieRingModule.compLieHom U₁
  (quaternionicCompactMatrixLieHom (p + 1) τ.action)
private local instance actualPositiveModule : LieModule ℂ g₁ U₁ := LieModule.compLieHom U₁
  (quaternionicCompactMatrixLieHom (p + 1) τ.action)
private local instance actualNegativeRing : LieRingModule g₂ U₂ := LieRingModule.compLieHom U₂
  (quaternionicCompactMatrixLieHom (q + 1) η.action)
private local instance actualNegativeModule : LieModule ℂ g₂ U₂ := LieModule.compLieHom U₂
  (quaternionicCompactMatrixLieHom (q + 1) η.action)
private local instance : LieRingModule (g₁ × g₂) (U₁ ⊗[ℂ] U₂) :=
  LieRingModule.compLieHom _ (exchangeTensorCompactLieAction (p := p) (q := q) (V := U₁) (W := U₂))
private local instance : LieModule ℂ (g₁ × g₂) (U₁ ⊗[ℂ] U₂) :=
  LieModule.compLieHom _ (exchangeTensorCompactLieAction (p := p) (q := q) (V := U₁) (W := U₂))


/-- Detect the local highest row on a compact tensor from the two line
actions and one vector of the required complementary weight. -/
theorem detected_local_type_of_matrix_actions
    (ξ : Weight (p + 1)) (ζ μ : Weight (q + 1)) (σ : Fin (q + 1) ⊕ Fin (q + 1))
    (hξ : (∑ i, ξ i) = 1) (hζ : ∀ i, (ζ i : ℤ) = minusculeShift μ σ i)
    (v : U₁) (z : U₂)
    (hv : IsHighestWeightVector (minusculeCartan (I := Fin (p + 1)))
      (minusculePositiveAlgebra p) (minusculeRowWeight (fun i ↦ (ξ i : ℂ))) v)
    (hz : IsHighestWeightVector (minusculeCartan (I := Fin (q + 1)))
      (minusculePositiveAlgebra q) (minusculeRowWeight (fun i ↦ (ζ i : ℂ))) z)
    (e : Fin 2 ↪ Fin (p + 1)) (f : Fin 2 ↪ Fin (q + 1))
    (k l : ℕ) (hk : k ≤ 1) (hμ₀ : μ (f 0) = k) (hμ₁ : μ (f 1) = l)
    (hσ : k = 1 → minusculeShiftDegree σ = -1)
    (F : (U₁ ⊗[ℂ] U₂) →ₗ[ℂ] (⨂[ℂ] i : Fin (q + 1), Sym[ℂ]^(μ i) (ℂ × ℂ)))
    (d : (g₁ × g₂) →ₗ[ℂ] Module.End ℂ (U₁ ⊗[ℂ] U₂))
    (hd : (exchangeTensorCompactLieAction (p := p) (q := q) (V := U₁) (W := U₂)).toLinearMap = d)
    (hline : ∀ (i : Fin 2) (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) (w : U₁ ⊗[ℂ] U₂),
      F (TensorProduct.map (quaternionicCompactMatrixAction (p + 1) τ.action
            (minusculeLineLieHom (e i) X)) LinearMap.id w +
          TensorProduct.map LinearMap.id (quaternionicCompactMatrixAction (q + 1) η.action
            (minusculeLineLieHom (f i) X)) w) =
        quaternionicSymmetricTensorFactorLieAction μ (f i) X (F w))
    (hhighest : ∃ w : U₁ ⊗[ℂ] U₂, w ≠ 0 ∧ F w = quaternionicResidualCoefficientHighest μ ∧
      d (exchangePlaneComplementTotal e, exchangePlaneComplementTotal f) w =
        ((∑ j : ExchangePlaneComplement f, μ j.val : ℕ) : ℂ) • w) :
    ∃ (T : LieSubmodule ℂ (exchangePlaneLocalLie e f) (U₁ ⊗[ℂ] U₂)) (ν : Weight 2),
      T ≤ exchangePlaneComplementWeightSpace (V := U₁) (W := U₂) e f
        (∑ j : ExchangePlaneComplement f, μ j.val) ∧
      LieModule.IsIrreducible ℂ (exchangePlaneLocalLie e f) T ∧ ν 1 ≤ ν 0 ∧
      ExchangePlaneSubmoduleHighestRow e f T ν ∧
      ((exchangeCoefficientPairProjection μ f).comp F).comp T.incl.toLinearMap ≠ 0 ∧
      ((k = 0 ∧ ((ν 0 = l ∧ ν 1 = 0) ∨ (ν 0 = l + 1 ∧ ν 1 = 1))) ∨
        (k = 1 ∧ ((ν 0 = l ∧ ν 1 = 1) ∨ (ν 0 = l + 1 ∧ ν 1 = 0)))) ∧
      (k = 0 → minusculeShiftDegree σ = -1 → ν 0 = l ∧ ν 1 = 0) := by
  obtain ⟨w, _, hFw, hw⟩ := hhighest
  have haction : exchangeTensorCompactAction (p := p) (q := q) (V := U₁) (W := U₂) = d :=
    (exchangeTensorCompactLieAction_toLinearMap (p := p) (q := q) (V := U₁) (W := U₂)).symm.trans hd
  rw [← haction] at hw
  exact originalQuaternionicTensor_exists_detected_small_local_type p q τ η ξ ζ μ σ hξ hζ
    v z hv hz e f k l hk hμ₀ hμ₁ hσ F (fun i X u ↦ hline i X u) w hw hFw

end ClassicalFPP.SectionFive
