import ClassicalFPP.SectionFiveExchangeConstituentExistence
import ClassicalFPP.SectionFiveQuaternionicCompactHermitianForm
import ClassicalFPP.CompactOrthogonality
import ClassicalFPP.SectionFiveQuaternionicMatrixLieAction
import ClassicalFPP.SectionFiveQuaternionicLocalFrobeniusRestriction

/-! Detected local constituents of the original quaternionic compact factor tensor. -/

noncomputable section
open LieAlgebra LieModule ClassicalFPP.RationalComodule
open scoped Classical TensorProduct InnerProductSpace ComplexConjugate DirectSum BigOperators
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing

attribute [local irreducible] quaternionicCompactDefiningLieEquiv lieAction exchangeTensorCompactLieAction
  exchangePlaneComplementWeightSpace quaternionicCompactMatrixLieHom

private theorem rationalTensor_exists_detected_local_constituent
    (p q : ℕ) {V W : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (c : RationalRepresentation (quaternionicCompactCoordinateAlgebra (p + 1)) V)
    (d : RationalRepresentation (quaternionicCompactCoordinateAlgebra (q + 1)) W)
    {Z : Type*} [AddCommGroup Z] [Module ℂ Z] :
    letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ) V :=
      LieRingModule.compLieHom V (quaternionicCompactMatrixLieHom (p + 1) c)
    letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ) V :=
      LieModule.compLieHom V (quaternionicCompactMatrixLieHom (p + 1) c)
    letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ) W :=
      LieRingModule.compLieHom W (quaternionicCompactMatrixLieHom (q + 1) d)
    letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ) W :=
      LieModule.compLieHom W (quaternionicCompactMatrixLieHom (q + 1) d)
    letI : LieRingModule
        (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ × LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ)
        (V ⊗[ℂ] W) := LieRingModule.compLieHom _
      (exchangeTensorCompactLieAction (p := p) (q := q) (V := V) (W := W))
    letI : LieModule ℂ
        (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ × LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ)
        (V ⊗[ℂ] W) := LieModule.compLieHom _
      (exchangeTensorCompactLieAction (p := p) (q := q) (V := V) (W := W))
    ∀ (e : Fin 2 ↪ Fin (p + 1)) (f : Fin 2 ↪ Fin (q + 1)) (b : ℕ)
      (F : (V ⊗[ℂ] W) →ₗ[ℂ] Z),
      F.comp (exchangePlaneComplementWeightSpace (V := V) (W := W) e f b).incl.toLinearMap ≠ 0 →
      ∃ T : LieSubmodule ℂ (exchangePlaneLocalLie e f) (V ⊗[ℂ] W),
        T ≤ exchangePlaneComplementWeightSpace (V := V) (W := W) e f b ∧
        LieModule.IsIrreducible ℂ (exchangePlaneLocalLie e f) T ∧
        F.comp T.incl.toLinearMap ≠ 0 := by
  letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ) V :=
    LieRingModule.compLieHom V (quaternionicCompactMatrixLieHom (p + 1) c)
  letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ) V :=
    LieModule.compLieHom V (quaternionicCompactMatrixLieHom (p + 1) c)
  letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ) W :=
    LieRingModule.compLieHom W (quaternionicCompactMatrixLieHom (q + 1) d)
  letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ) W :=
    LieModule.compLieHom W (quaternionicCompactMatrixLieHom (q + 1) d)
  letI : LieRingModule
      (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ × LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ)
      (V ⊗[ℂ] W) := LieRingModule.compLieHom _
    (exchangeTensorCompactLieAction (p := p) (q := q) (V := V) (W := W))
  letI : LieModule ℂ
      (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ × LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ)
      (V ⊗[ℂ] W) := LieModule.compLieHom _
    (exchangeTensorCompactLieAction (p := p) (q := q) (V := V) (W := W))
  intro e f b F hF
  obtain ⟨h, hsym, hadj, hpos⟩ := quaternionicCompact_exists_positive_adjoint_form (p + 1) c
  obtain ⟨k, ksym, kadj, kpos⟩ := quaternionicCompact_exists_positive_adjoint_form (q + 1) d
  trace "rational local constituent: both positive forms obtained"
  letI : InnerProductSpace.Core ℂ V := positiveHermitianCore h hsym hpos
  letI : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  letI : SeminormedAddCommGroup V := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
  letI : InnerProductSpace ℂ V := InnerProductSpace.ofCore inferInstance
  letI : InnerProductSpace.Core ℂ W := positiveHermitianCore k ksym kpos
  letI : NormedAddCommGroup W := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  letI : SeminormedAddCommGroup W := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
  letI : InnerProductSpace ℂ W := InnerProductSpace.ofCore inferInstance
  have hV : ∀ X : LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ, ∀ u v : V,
      ⟪⁅X, u⁆, v⟫_ℂ = ⟪u, ⁅compactSymplecticAdjoint X, v⁆⟫_ℂ := by
    intro X u v
    change h (quaternionicCompactMatrixLieHom (p + 1) c X u) v =
      h u (quaternionicCompactMatrixLieHom (p + 1) c (compactSymplecticAdjoint X) v)
    simpa only [quaternionicCompactMatrixLieHom_apply] using hadj X u v
  have hW : ∀ X : LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ, ∀ u v : W,
      ⟪⁅X, u⁆, v⟫_ℂ = ⟪u, ⁅compactSymplecticAdjoint X, v⁆⟫_ℂ := by
    intro X u v
    change k (quaternionicCompactMatrixLieHom (q + 1) d X u) v =
      k u (quaternionicCompactMatrixLieHom (q + 1) d (compactSymplecticAdjoint X) v)
    simpa only [quaternionicCompactMatrixLieHom_apply] using kadj X u v
  trace "rational local constituent: both adjoint identities obtained"
  exact exchangePlaneComplement_exists_irreducible_detected (p := p) (q := q)
    (V := V) (W := W) hV hW e f b F hF

section FrobeniusRestriction
attribute [local irreducible] quaternionicSymmetricTensorLieAction
  quaternionicSymmetricTensorFactorLieAction exchangeTensorCompactAction
variable {p q : ℕ} {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  [LieRingModule (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ) V]
  [LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ) V]
  [LieRingModule (LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ) W]
  [LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ) W]
local notation "G" => (⨁ _ : Fin 2, LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
private local instance : LieRingModule
    (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ × LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ)
    (V ⊗[ℂ] W) := LieRingModule.compLieHom _
  (exchangeTensorCompactLieAction (p := p) (q := q) (V := V) (W := W))
private local instance : LieModule ℂ
    (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ × LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ)
    (V ⊗[ℂ] W) := LieModule.compLieHom _
  (exchangeTensorCompactLieAction (p := p) (q := q) (V := V) (W := W))
private local instance fibreGroup (β : Weight 2) :
    AddCommGroup (⨂[ℂ] i : Fin 2, Sym[ℂ]^(β i) (ℂ × ℂ)) :=
  Module.addCommMonoidToAddCommGroup ℂ
private local instance fibreRing (β : Weight 2) :
    LieRingModule G (⨂[ℂ] i : Fin 2, Sym[ℂ]^(β i) (ℂ × ℂ)) :=
  LieRingModule.compLieHom _ (quaternionicSymmetricTensorLieAction β)
private local instance fibreModule (β : Weight 2) :
    LieModule ℂ G (⨂[ℂ] i : Fin 2, Sym[ℂ]^(β i) (ℂ × ℂ)) :=
  LieModule.compLieHom _ (quaternionicSymmetricTensorLieAction β)

/-- The restriction of the given map to the actual local constituent is
a nonzero homomorphism to the selected two symmetric powers, after the
prescribed complementary contraction. All Lie actions are the existing
pullbacks along the fixed local and independent-line inclusions. -/
def ExchangePlaneFrobeniusRestriction
    (e : Fin 2 ↪ Fin (p + 1)) (f : Fin 2 ↪ Fin (q + 1)) (lam : Weight (q + 1))
    (F : (V ⊗[ℂ] W) →ₗ[ℂ] (⨂[ℂ] i : Fin (q + 1), Sym[ℂ]^(lam i) (ℂ × ℂ)))
    (T : LieSubmodule ℂ (exchangePlaneLocalLie e f) (V ⊗[ℂ] W)) : Prop :=
  let a := (LieModule.toEnd ℂ (exchangePlaneLocalLie e f) T).comp
    (exchangePlaneLocalLieEquiv e f).toLieHom
  letI : LieRingModule exchangeLie T := LieRingModule.compLieHom T a
  letI : LieModule ℂ exchangeLie T := LieModule.compLieHom T a
  letI : LieRingModule G T := LieRingModule.compLieHom T (exchangeIndependentModuleAction T)
  letI : LieModule ℂ G T := LieModule.compLieHom T (exchangeIndependentModuleAction T)
  ∃ Φ : T →ₗ⁅ℂ,G⁆ (⨂[ℂ] i : Fin 2, Sym[ℂ]^(lam (f i)) (ℂ × ℂ)),
    Φ ≠ 0 ∧ Φ.toLinearMap =
      ((exchangeCoefficientPairProjection lam f).comp F).comp T.incl.toLinearMap

private theorem exchangePlaneFrobeniusRestriction_of_nonzero
    (e : Fin 2 ↪ Fin (p + 1)) (f : Fin 2 ↪ Fin (q + 1)) (lam : Weight (q + 1))
    (F : (V ⊗[ℂ] W) →ₗ[ℂ] (⨂[ℂ] i : Fin (q + 1), Sym[ℂ]^(lam i) (ℂ × ℂ)))
    (hline : ∀ (i : Fin 2) (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) (w : V ⊗[ℂ] W),
      F (exchangeTensorCompactAction (V := V) (W := W)
        (minusculeLineLieHom (e i) X, minusculeLineLieHom (f i) X) w) =
          quaternionicSymmetricTensorFactorLieAction lam (f i) X (F w))
    (T : LieSubmodule ℂ (exchangePlaneLocalLie e f) (V ⊗[ℂ] W))
    (hT : ((exchangeCoefficientPairProjection lam f).comp F).comp T.incl.toLinearMap ≠ 0) :
    ExchangePlaneFrobeniusRestriction e f lam F T := by
  unfold ExchangePlaneFrobeniusRestriction
  intro a
  letI : LieRingModule exchangeLie T := LieRingModule.compLieHom T a
  letI : LieModule ℂ exchangeLie T := LieModule.compLieHom T a
  letI : LieRingModule G T := LieRingModule.compLieHom T (exchangeIndependentModuleAction T)
  letI : LieModule ℂ G T := LieModule.compLieHom T (exchangeIndependentModuleAction T)
  have hr : ∃ Φ : T →ₗ⁅ℂ,G⁆ (⨂[ℂ] i : Fin 2, Sym[ℂ]^(lam (f i)) (ℂ × ℂ)),
      Φ.toLinearMap = ((exchangeCoefficientPairProjection lam f).comp F).comp T.incl.toLinearMap :=
    exchangePlane_exists_independent_frobenius_restriction
      (p := p) (q := q) (V := V) (W := W) e f lam F hline T
  obtain ⟨Φ, hΦ⟩ := hr
  refine ⟨Φ, ?_, hΦ⟩
  intro hz
  exact hT (hΦ.symm.trans (congrArg LieModuleHom.toLinearMap hz))
end FrobeniusRestriction

variable (p q : ℕ)
  (τ : CompactType (quaternionicCompactCoordinateAlgebra (p + 1)))
  (η : CompactType (quaternionicCompactCoordinateAlgebra (q + 1)))
local notation "g₁" => LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ
local notation "g₂" => LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ
local notation "U₁" => (Fin τ.dim → ℂ)
local notation "U₂" => (Fin η.dim → ℂ)
private local instance : LieRingModule g₁ U₁ := LieRingModule.compLieHom U₁
  (quaternionicCompactMatrixLieHom (p + 1) τ.action)
private local instance : LieModule ℂ g₁ U₁ := LieModule.compLieHom U₁
  (quaternionicCompactMatrixLieHom (p + 1) τ.action)
private local instance : LieRingModule g₂ U₂ := LieRingModule.compLieHom U₂
  (quaternionicCompactMatrixLieHom (q + 1) η.action)
private local instance : LieModule ℂ g₂ U₂ := LieModule.compLieHom U₂
  (quaternionicCompactMatrixLieHom (q + 1) η.action)
private local instance productTensorRing : LieRingModule (g₁ × g₂) (U₁ ⊗[ℂ] U₂) :=
  LieRingModule.compLieHom _ (exchangeTensorCompactLieAction (p := p) (q := q) (V := U₁) (W := U₂))
private local instance productTensorModule : LieModule ℂ (g₁ × g₂) (U₁ ⊗[ℂ] U₂) :=
  LieModule.compLieHom _ (exchangeTensorCompactLieAction (p := p) (q := q) (V := U₁) (W := U₂))

/-- For the original compact factor types, a map nonzero on the actual
complementary weight space detects an irreducible local constituent.
The required positive forms and adjoint identities are constructed from
the previously proved rational compact-group theorem. -/
theorem originalQuaternionicTensor_exists_detected_local_constituent
    (e : Fin 2 ↪ Fin (p + 1)) (f : Fin 2 ↪ Fin (q + 1)) (b : ℕ)
    {Z : Type*} [AddCommGroup Z] [Module ℂ Z] (F : (U₁ ⊗[ℂ] U₂) →ₗ[ℂ] Z)
    (hF : F.comp (exchangePlaneComplementWeightSpace (V := U₁) (W := U₂) e f b).incl.toLinearMap ≠ 0) :
    ∃ T : LieSubmodule ℂ (exchangePlaneLocalLie e f) (U₁ ⊗[ℂ] U₂),
      T ≤ exchangePlaneComplementWeightSpace (V := U₁) (W := U₂) e f b ∧
      LieModule.IsIrreducible ℂ (exchangePlaneLocalLie e f) T ∧
      F.comp T.incl.toLinearMap ≠ 0 := by
  exact rationalTensor_exists_detected_local_constituent p q τ.action η.action e f b F hF

/-- An original tensor mapping a vector of the prescribed complementary
weight to the actual highest coefficient has a detected irreducible local
constituent with a nonzero Frobenius homomorphism in the original direction. -/
theorem originalQuaternionicTensor_exists_detected_local_frobenius
    (e : Fin 2 ↪ Fin (p + 1)) (f : Fin 2 ↪ Fin (q + 1)) (lam : Weight (q + 1))
    (F : (U₁ ⊗[ℂ] U₂) →ₗ[ℂ] (⨂[ℂ] i : Fin (q + 1), Sym[ℂ]^(lam i) (ℂ × ℂ)))
    (hline : ∀ (i : Fin 2) (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) (w : U₁ ⊗[ℂ] U₂),
      F (exchangeTensorCompactAction (V := U₁) (W := U₂)
        (minusculeLineLieHom (e i) X, minusculeLineLieHom (f i) X) w) =
          quaternionicSymmetricTensorFactorLieAction lam (f i) X (F w))
    (w : U₁ ⊗[ℂ] U₂)
    (hw : exchangeTensorCompactAction (V := U₁) (W := U₂)
      (exchangePlaneComplementTotal e, exchangePlaneComplementTotal f) w =
        ((∑ j : ExchangePlaneComplement f, lam j.val : ℕ) : ℂ) • w)
    (hFw : F w = quaternionicResidualCoefficientHighest lam) :
    ∃ T : LieSubmodule ℂ (exchangePlaneLocalLie e f) (U₁ ⊗[ℂ] U₂),
      T ≤ exchangePlaneComplementWeightSpace (V := U₁) (W := U₂) e f
        (∑ j : ExchangePlaneComplement f, lam j.val) ∧
      LieModule.IsIrreducible ℂ (exchangePlaneLocalLie e f) T ∧
      ExchangePlaneFrobeniusRestriction e f lam F T := by
  trace "original local Frobenius: constructing the complementary restriction"
  letI : AddCommGroup (⨂[ℂ] i : Fin 2, Sym[ℂ]^(lam (f i)) (ℂ × ℂ)) :=
    Module.addCommMonoidToAddCommGroup ℂ
  let P := exchangeCoefficientPairProjection lam f
  let K := exchangePlaneComplementWeightSpace (V := U₁) (W := U₂) e f
    (∑ j : ExchangePlaneComplement f, lam j.val)
  have hwK : w ∈ K := (mem_exchangePlaneComplementWeightSpace e f _ w).mpr hw
  have hn : (P.comp F).comp K.incl.toLinearMap ≠ 0 := by
    intro hz
    have h := LinearMap.congr_fun hz ⟨w, hwK⟩
    change P (F w) = 0 at h
    rw [hFw] at h
    exact quaternionicResidualCoefficientHighest_ne_zero (fun i : Fin 2 ↦ lam (f i))
      ((exchangeCoefficientPairProjection_highest lam f).symm.trans h)
  obtain ⟨T, hTK, hi, hT⟩ :=
    originalQuaternionicTensor_exists_detected_local_constituent p q τ η e f
      (∑ j : ExchangePlaneComplement f, lam j.val)
      (Z := ⨂[ℂ] i : Fin 2, Sym[ℂ]^(lam (f i)) (ℂ × ℂ)) (P.comp F) hn
  exact ⟨T, hTK, hi, exchangePlaneFrobeniusRestriction_of_nonzero e f lam F hline T hT⟩

end ClassicalFPP.SectionFive
