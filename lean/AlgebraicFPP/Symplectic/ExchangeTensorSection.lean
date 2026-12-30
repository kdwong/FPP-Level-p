import AlgebraicFPP.Symplectic.ExchangeCoefficientSupport
import ClassicalFPP.SectionFiveQuaternionicLocalFrobeniusRestriction
import ClassicalFPP.SectionFiveExchangeFrobeniusTypes
import ClassicalFPP.LieIrreduciblePullbackEquiv
import SharedGK.Modules.Basic
import ClassicalFPP.SectionFiveQuaternionicDetectedLocalTypes
import ClassicalFPP.SectionFiveExchangeComplementWeightSpace

/-! The detected two-plane representation and its Frobenius section. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped Classical TensorProduct DirectSum BigOperators
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1140000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local instance 100] LieRing.ofAssociativeRing
private local instance twoPlaneTensorGroup (degrees : Weight 2) :
    AddCommGroup (⨂[ℂ] i : Fin 2, Sym[ℂ]^(degrees i) (ℂ × ℂ)) :=
  Module.addCommMonoidToAddCommGroup ℂ


/-- The detected representation, with its embedding in the tensor product
and the split map to the two factors of the inducing representation. -/
def HasExchangeTensorSection {r s : ℕ} {U : Type} [AddCommGroup U] [Module ℂ U]
    (μ : Weight s) (σ : Fin s ⊕ Fin s)
    (e : Fin 2 ↪ Fin r) (f : Fin 2 ↪ Fin s)
    (F : U →ₗ[ℂ] (⨂[ℂ] i : Fin s, Sym[ℂ]^(μ i) (ℂ × ℂ)))
    (d : (LieAlgebra.Symplectic.sp (Fin r) ℂ × LieAlgebra.Symplectic.sp (Fin s) ℂ) →ₗ[ℂ]
      Module.End ℂ U) : Prop :=
  ∃ (T : Submodule ℂ U) (R : exchangeLie →ₗ⁅ℂ⁆ Module.End ℂ T) (θ : Weight 2),
    θ 1 ≤ θ 0 ∧
    ((μ (f 0) = 0 ∧ ((θ 0 = μ (f 1) ∧ θ 1 = 0) ∨ (θ 0 = μ (f 1) + 1 ∧ θ 1 = 1))) ∨
      (μ (f 0) = 1 ∧ ((θ 0 = μ (f 1) ∧ θ 1 = 1) ∨ (θ 0 = μ (f 1) + 1 ∧ θ 1 = 0)))) ∧
    (μ (f 0) = 0 → minusculeShiftDegree σ = -1 → θ 0 = μ (f 1) ∧ θ 1 = 0) ∧
    (∃ v : T, v ≠ 0 ∧
      (∀ x y : ℂ, R (exchangeH x y) v = ((θ 0 : ℂ) * x + (θ 1 : ℂ) * y) • v) ∧
      R (exchangeE 0) v = 0 ∧ R (exchangeE 1) v = 0) ∧
    (∀ X u, (R X u).val = d (exchangePlaneLeviLieHom e (X, 0),
      exchangePlaneLeviLieHom f (X, 0)) u.val) ∧
    (∀ u : T, d (exchangePlaneComplementTotal e, exchangePlaneComplementTotal f) u.val =
      ((∑ j : ExchangePlaneComplement f, μ j.val : ℕ) : ℂ) • u.val) ∧
    (letI : LieRingModule exchangeLie T := LieRingModule.compLieHom T R
     letI : LieModule ℂ exchangeLie T := LieModule.compLieHom T R
     LieModule.IsIrreducible ℂ exchangeLie T) ∧
    (let G := ⨁ _ : Fin 2, LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
     let μ₀ : Weight 2 := fun i ↦ μ (f i)
     let W₂ := ⨂[ℂ] j : Fin 2, Sym[ℂ]^(μ₀ j) (ℂ × ℂ)
     letI : LieRingModule exchangeLie T := LieRingModule.compLieHom T R
     letI : LieModule ℂ exchangeLie T := LieModule.compLieHom T R
     letI : LieRingModule G T := LieRingModule.compLieHom T (exchangeIndependentModuleAction T)
     letI : LieModule ℂ G T := LieModule.compLieHom T (exchangeIndependentModuleAction T)
     letI : LieRingModule G W₂ := LieRingModule.compLieHom W₂ (quaternionicSymmetricTensorLieAction μ₀)
     letI : LieModule ℂ G W₂ := LieModule.compLieHom _ (quaternionicSymmetricTensorLieAction μ₀)
     ∃ (Φ : T →ₗ⁅ℂ,G⁆ W₂) (ψ : W₂ →ₗ⁅ℂ,G⁆ T), Φ ≠ 0 ∧
       (∀ u, Φ u = exchangeCoefficientPairProjection μ f (F u.val)) ∧ ∀ w, Φ (ψ w) = w)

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
theorem exchange_section_of_matrix_actions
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
    HasExchangeTensorSection μ σ e f F d := by
  subst k
  subst l
  obtain ⟨T, θ, ht, hi, hdom, hhigh, hcoeff, hrows, hneg⟩ :=
    detected_local_type_of_matrix_actions p q τ η ξ ζ μ σ hξ hζ v z hv hz
      e f _ _ hk rfl rfl hσ F d hd hline hhighest
  let 𝔩 := exchangePlaneLocalLie e f
  let R := (LieModule.toEnd ℂ 𝔩 T).comp (exchangePlaneLocalLieEquiv e f).toLieHom
  refine ⟨T.toSubmodule, R, θ, hdom, hrows, hneg, hhigh, ?_, ?_, ?_, ?_⟩
  · intro X u
    exact congrArg (fun A ↦ A (exchangePlanePairedLieHom e f X) u.val) hd
  · intro u
    have hm := (mem_exchangePlaneComplementWeightSpace (p := p) (q := q)
      (V := U₁) (W := U₂) e f (∑ i : ExchangePlaneComplement f, μ i.val) u.val).mp
        (ht u.property)
    exact (congrArg (fun A ↦ A (exchangePlaneComplementTotal e, exchangePlaneComplementTotal f)
      u.val) hd.symm).trans hm
  · letI : LieModule.IsIrreducible ℂ 𝔩 T := hi
    letI : Nontrivial T := LieModule.nontrivial_of_isIrreducible ℂ 𝔩 T
    letI : LieRingModule exchangeLie T := LieRingModule.compLieHom T R
    letI : LieModule ℂ exchangeLie T := LieModule.compLieHom T R
    exact lieIrreducible_pullback_equiv (exchangePlaneLocalLieEquiv e f) (M := T)
  · intro G μ₀ W₂
    letI : LieRingModule exchangeLie T := LieRingModule.compLieHom T R
    letI : LieModule ℂ exchangeLie T := LieModule.compLieHom T R
    letI : LieRingModule G T := LieRingModule.compLieHom T (exchangeIndependentModuleAction T)
    letI : LieModule ℂ G T := LieModule.compLieHom T (exchangeIndependentModuleAction T)
    letI : LieRingModule G W₂ := LieRingModule.compLieHom W₂ (quaternionicSymmetricTensorLieAction μ₀)
    letI : LieModule ℂ G W₂ := LieModule.compLieHom W₂ (quaternionicSymmetricTensorLieAction μ₀)
    refine (exchangePlane_exists_independent_frobenius_restriction
      (p := p) (q := q) (V := U₁) (W := U₂) e f μ F (fun i X w ↦ hline i X w) T).elim ?_
    intro Φ hΦ
    have hΦ₀ : Φ ≠ 0 := by
      intro h
      exact hcoeff (hΦ.symm.trans (congrArg LieModuleHom.toLinearMap h))
    refine (exchangeIndependent_frobenius_section μ₀ (M := T) Φ hΦ₀).elim ?_
    intro ψ hψ
    exact ⟨Φ, ψ, hΦ₀, fun u ↦ LinearMap.congr_fun hΦ u, hψ.1⟩

end ClassicalFPP.SectionFive
