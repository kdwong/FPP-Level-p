import ClassicalFPP.SectionFiveQuaternionicLocalConstituent
import ClassicalFPP.SectionFiveExchangeConstituentTypes
import ClassicalFPP.SectionFiveExchangeHighestExistence
import ClassicalFPP.SectionFiveQuaternionicRationalIrreducible
import Mathlib.Algebra.Lie.Semisimple.Basic

/-! Local exchange rows constructed from the original compact tensor and Frobenius map. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped Classical TensorProduct DirectSum BigOperators
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing

section LocalRows
variable {p q : ℕ} {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  [vLieRing : LieRingModule (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ) V]
  [vLieModule : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ) V]
  [wLieRing : LieRingModule (LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ) W]
  [wLieModule : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ) W]
local notation "g₁" => LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ
local notation "g₂" => LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ
local notation "G" => (⨁ _ : Fin 2, LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
private local instance : LieRingModule (g₁ × g₂) (V ⊗[ℂ] W) :=
  LieRingModule.compLieHom _ (exchangeTensorCompactLieAction (p := p) (q := q) (V := V) (W := W))
private local instance : LieModule ℂ (g₁ × g₂) (V ⊗[ℂ] W) :=
  LieModule.compLieHom _ (exchangeTensorCompactLieAction (p := p) (q := q) (V := V) (W := W))
private local instance fibreGroup (β : Weight 2) :
    AddCommGroup (⨂[ℂ] i : Fin 2, Sym[ℂ]^(β i) (ℂ × ℂ)) :=
  Module.addCommMonoidToAddCommGroup ℂ
private local instance fibreRing (β : Weight 2) :
    LieRingModule G (⨂[ℂ] i : Fin 2, Sym[ℂ]^(β i) (ℂ × ℂ)) :=
  LieRingModule.compLieHom _ (quaternionicSymmetricTensorLieAction β)
private local instance fibreModule (β : Weight 2) :
    LieModule ℂ G (⨂[ℂ] i : Fin 2, Sym[ℂ]^(β i) (ℂ × ℂ)) :=
  LieModule.compLieHom _ (quaternionicSymmetricTensorLieAction β)

attribute [local irreducible] quaternionicSymmetricTensorLieAction
  quaternionicSymmetricTensorFactorLieAction exchangeTensorCompactLieAction exchangeTensorCompactAction

/-- A row is highest for the actual local constituent when its pullback
along the prescribed local Lie isomorphism has a nonzero vector with the
specified Cartan character and annihilated by both positive simple roots. -/
def ExchangePlaneSubmoduleHighestRow
    (e : Fin 2 ↪ Fin (p + 1)) (f : Fin 2 ↪ Fin (q + 1))
    (T : LieSubmodule ℂ (exchangePlaneLocalLie e f) (V ⊗[ℂ] W)) (ν : Weight 2) : Prop :=
  let a := (LieModule.toEnd ℂ (exchangePlaneLocalLie e f) T).comp
    (exchangePlaneLocalLieEquiv e f).toLieHom
  ∃ u : T, u ≠ 0 ∧
    (∀ x y : ℂ, a (exchangeH x y) u = (((ν 0 : ℂ) * x + (ν 1 : ℂ) * y) • u : T)) ∧
    a (exchangeE 0) u = 0 ∧ a (exchangeE 1) u = 0

private theorem detected_local_highest_row_types
    [Module.Finite ℂ V] [Module.Finite ℂ W]
    [LieModule.IsIrreducible ℂ g₁ V] [LieModule.IsIrreducible ℂ g₂ W]
    (ξ : Weight (p + 1)) (ζ μ : Weight (q + 1)) (σ : Fin (q + 1) ⊕ Fin (q + 1))
    (hξ : (∑ i, ξ i) = 1) (hζ : ∀ i, (ζ i : ℤ) = minusculeShift μ σ i)
    (v : V) (z : W)
    (hv : IsHighestWeightVector (minusculeCartan (I := Fin (p + 1)))
      (minusculePositiveAlgebra p) (minusculeRowWeight (fun i ↦ (ξ i : ℂ))) v)
    (hz : IsHighestWeightVector (minusculeCartan (I := Fin (q + 1)))
      (minusculePositiveAlgebra q) (minusculeRowWeight (fun i ↦ (ζ i : ℂ))) z)
    (e : Fin 2 ↪ Fin (p + 1)) (f : Fin 2 ↪ Fin (q + 1))
    (k l : ℕ) (hk : k ≤ 1) (hμ₀ : μ (f 0) = k) (hμ₁ : μ (f 1) = l)
    (hσ : k = 1 → minusculeShiftDegree σ = -1)
    (F : (V ⊗[ℂ] W) →ₗ[ℂ] (⨂[ℂ] i : Fin (q + 1), Sym[ℂ]^(μ i) (ℂ × ℂ)))
    (T : LieSubmodule ℂ (exchangePlaneLocalLie e f) (V ⊗[ℂ] W))
    (hTK : T ≤ exchangePlaneComplementWeightSpace (V := V) (W := W) e f
      (∑ j : ExchangePlaneComplement f, μ j.val))
    (hi : LieModule.IsIrreducible ℂ (exchangePlaneLocalLie e f) T)
    (hΦex : ExchangePlaneFrobeniusRestriction e f μ F T) :
    ∃ ν : Weight 2, ν 1 ≤ ν 0 ∧ ExchangePlaneSubmoduleHighestRow e f T ν ∧
      ((exchangeCoefficientPairProjection μ f).comp F).comp T.incl.toLinearMap ≠ 0 ∧
      ((k = 0 ∧ ((ν 0 = l ∧ ν 1 = 0) ∨ (ν 0 = l + 1 ∧ ν 1 = 1))) ∨
        (k = 1 ∧ ((ν 0 = l ∧ ν 1 = 1) ∨ (ν 0 = l + 1 ∧ ν 1 = 0)))) ∧
      (k = 0 → minusculeShiftDegree σ = -1 → ν 0 = l ∧ ν 1 = 0) := by
  letI : LieModule.IsIrreducible ℂ (exchangePlaneLocalLie e f) T := hi
  letI : Nontrivial T := LieModule.nontrivial_of_isIrreducible ℂ (exchangePlaneLocalLie e f) T
  letI : Module.Finite ℂ T := Module.Finite.of_injective T.incl.toLinearMap Subtype.val_injective
  have hI := lieIrreducible_pullback_equiv (R := ℂ) (L := exchangeLie)
    (K := exchangePlaneLocalLie e f) (M := T) (exchangePlaneLocalLieEquiv e f)
  let a := (LieModule.toEnd ℂ (exchangePlaneLocalLie e f) T).comp
    (exchangePlaneLocalLieEquiv e f).toLieHom
  letI : LieRingModule exchangeLie T := LieRingModule.compLieHom T a
  letI : LieModule ℂ exchangeLie T := LieModule.compLieHom T a
  letI : LieModule.IsIrreducible ℂ exchangeLie T := hI
  obtain ⟨ν, hν, u, hu, hH, hE₀, hE₁⟩ := exists_exchange_dominant_highest_vector (M := T)
  letI : LieRingModule G T := LieRingModule.compLieHom T (exchangeIndependentModuleAction T)
  letI : LieModule ℂ G T := LieModule.compLieHom T (exchangeIndependentModuleAction T)
  unfold ExchangePlaneFrobeniusRestriction at hΦex
  obtain ⟨Φ, hΦ, hmap⟩ := hΦex
  have hrow : (fun i : Fin 2 ↦ μ (f i)) = ![k, l] := by
    funext i
    fin_cases i <;> assumption
  have htypes (β : Weight 2) (hβ : β = ![k, l])
      (Ψ : T →ₗ⁅ℂ,G⁆ (⨂[ℂ] i : Fin 2, Sym[ℂ]^(β i) (ℂ × ℂ))) (hΨ : Ψ ≠ 0) :
      (k = 0 ∧ ((ν 0 = l ∧ ν 1 = 0) ∨ (ν 0 = l + 1 ∧ ν 1 = 1))) ∨
        (k = 1 ∧ ((ν 0 = l ∧ ν 1 = 1) ∨ (ν 0 = l + 1 ∧ ν 1 = 0))) := by
    subst β
    exact exchangePlane_submodule_small_frobenius_types
      ξ ζ μ σ hξ hζ v z hv hz e f T hTK hI k l hk hμ₀ hμ₁ hσ ν hν u hu hH hE₀ hE₁ Ψ hΨ
  have ht := htypes (fun i ↦ μ (f i)) hrow Φ hΦ
  refine ⟨ν, hν, ⟨u, hu, hH, hE₀, hE₁⟩, ?_, ht, ?_⟩
  · intro hzero
    apply hΦ
    apply LieModuleHom.ext
    intro t
    exact LinearMap.congr_fun (hmap.trans hzero) t
  · intro hk₀ hminus
    have hd := exchangePlane_submodule_signed_degree_bound ξ ζ μ σ hξ hζ v z hv hz
      e f T hTK ν u hu hH
    rw [hμ₀, hμ₁, hk₀, hminus] at hd
    rcases ht with ⟨_, h⟩ | ⟨h, _⟩
    · rcases h with h | ⟨h₀, h₁⟩
      · exact h
      · rw [h₀, h₁] at hd
        omega
    · omega
end LocalRows

attribute [local irreducible] quaternionicSymmetricTensorLieAction
  quaternionicSymmetricTensorFactorLieAction exchangeTensorCompactLieAction exchangeTensorCompactAction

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

/-- The original first-box and signed-shift tensor supplies an actual
detected local highest row in precisely the paper's two-row list. The
local constituent, highest row, and Frobenius map are all constructed. -/
theorem originalQuaternionicTensor_exists_detected_small_local_type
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
    (hline : ∀ (i : Fin 2) (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) (w : U₁ ⊗[ℂ] U₂),
      F (exchangeTensorCompactAction (V := U₁) (W := U₂)
        (minusculeLineLieHom (e i) X, minusculeLineLieHom (f i) X) w) =
          quaternionicSymmetricTensorFactorLieAction μ (f i) X (F w))
    (w : U₁ ⊗[ℂ] U₂)
    (hw : exchangeTensorCompactAction (V := U₁) (W := U₂)
      (exchangePlaneComplementTotal e, exchangePlaneComplementTotal f) w =
        ((∑ j : ExchangePlaneComplement f, μ j.val : ℕ) : ℂ) • w)
    (hFw : F w = quaternionicResidualCoefficientHighest μ) :
    ∃ (T : LieSubmodule ℂ (exchangePlaneLocalLie e f) (U₁ ⊗[ℂ] U₂)) (ν : Weight 2),
      T ≤ exchangePlaneComplementWeightSpace (V := U₁) (W := U₂) e f
        (∑ j : ExchangePlaneComplement f, μ j.val) ∧
      LieModule.IsIrreducible ℂ (exchangePlaneLocalLie e f) T ∧ ν 1 ≤ ν 0 ∧
      ExchangePlaneSubmoduleHighestRow e f T ν ∧
      ((exchangeCoefficientPairProjection μ f).comp F).comp T.incl.toLinearMap ≠ 0 ∧
      ((k = 0 ∧ ((ν 0 = l ∧ ν 1 = 0) ∨ (ν 0 = l + 1 ∧ ν 1 = 1))) ∨
        (k = 1 ∧ ((ν 0 = l ∧ ν 1 = 1) ∨ (ν 0 = l + 1 ∧ ν 1 = 0)))) ∧
      (k = 0 → minusculeShiftDegree σ = -1 → ν 0 = l ∧ ν 1 = 0) := by
  letI : LieModule.IsIrreducible ℂ g₁ U₁ := originalCompactType_symplecticIrreducible (p + 1) τ
  letI : LieModule.IsIrreducible ℂ g₂ U₂ := originalCompactType_symplecticIrreducible (q + 1) η
  trace "original local rows: both global irreducibility assertions obtained"
  obtain ⟨T, hTK, hi, hΦex⟩ := originalQuaternionicTensor_exists_detected_local_frobenius
    p q τ η e f μ F hline w hw hFw
  trace "original local rows: actual local constituent obtained"
  have ht := detected_local_highest_row_types (p := p) (q := q) (V := U₁) (W := U₂)
    (vLieRing := actualPositiveRing p τ) (vLieModule := actualPositiveModule p τ)
    (wLieRing := actualNegativeRing q η) (wLieModule := actualNegativeModule q η)
    ξ ζ μ σ hξ hζ v z hv hz e f k l hk hμ₀ hμ₁ hσ F T hTK hi hΦex
  obtain ⟨ν, hν, hhighest, hF, htypes, hminus⟩ := ht
  exact ⟨T, ν, hTK, hi, hν, hhighest, hF, htypes, hminus⟩

end ClassicalFPP.SectionFive
