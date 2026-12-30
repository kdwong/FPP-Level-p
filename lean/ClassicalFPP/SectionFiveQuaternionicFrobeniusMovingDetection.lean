import ClassicalFPP.SectionFiveQuaternionicMovingTensorDetector
import ClassicalFPP.SectionFiveQuaternionicFrobeniusHighestCoefficient

/-! Detection by every actual nonzero quaternionic Frobenius map. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionSix TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false
set_option maxHeartbeats 300000

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
  quaternionicResidualOrdinarySymmetricCoefficient
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

variable (n m : ℕ) (η : CompactType (quaternionicCompactCoordinateAlgebra (n + 1)))
local notation "s" => n + 1
local notation "g" => LieAlgebra.Symplectic.sp (Fin s) ℂ
local notation "h" => minusculeCartan (I := Fin s)
local notation "V" => (Fin η.dim → ℂ)
local notation "E₁" => (Fin (s + m) ⊕ Fin (s + m) → ℂ)
local notation "E₂" => (Fin s ⊕ Fin s → ℂ)
private local instance : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance typeComodule :
    TauCeti.Comodule ℂ (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra s) V := η.action
private local instance typeLieRing : LieRingModule g V :=
  LieRingModule.compLieHom V ((lieAction V).comp
    (quaternionicCompactDefiningLieEquiv s).symm.toLieHom)
private local instance typeLieModule : LieModule ℂ g V :=
  LieModule.compLieHom V ((lieAction V).comp
    (quaternionicCompactDefiningLieEquiv s).symm.toLieHom)
private local instance definingLieRing : LieRingModule g E₂ :=
  LieRingModule.compLieHom E₂ minusculeDefiningLieHom
private local instance definingLieModule : LieModule ℂ g E₂ :=
  LieModule.compLieHom E₂ minusculeDefiningLieHom

/-- The actual moving trace detects a generated highest constituent with
its canonical admissible signed shift. -/
def QuaternionicShiftedMovingDetected (μ : Weight s) (I : Finset (Fin s))
    {Wout : Type} [AddCommGroup Wout] [Module ℂ Wout] (F : V →ₗ[ℂ] Wout) : Prop :=
    ∃ σ : Fin s ⊕ Fin s,
      (Antitone (minusculeShift μ σ) ∧ ∀ j, 0 ≤ minusculeShift μ σ j) ∧
      (if ∃ i ∈ I, μ i = 1 then
        ∃ R, σ = .inr R ∧ μ R = 1 ∧ ∀ j, R < j → μ j ≠ 1
       else ∃ R, σ = .inl R ∧ μ R = 0 ∧ ∀ j, j < R → μ j ≠ 0) ∧
      ∃ t : V ⊗[ℂ] E₂, IsHighestWeightVector h (minusculePositiveAlgebra n)
        (minusculeRowWeight (fun j ↦ (μ j : ℂ)) + minusculeSignedWeight σ) t ∧
        LieModule.IsIrreducible ℂ g (LieSubmodule.lieSpan ℂ g {t}) ∧
        (quaternionicMovingTensorEvaluation s m I F).comp
          (TensorProduct.map (LinearMap.id : E₁ →ₗ[ℂ] E₁)
            (LieSubmodule.lieSpan ℂ g {t}).toSubmodule.subtype) ≠ 0

private theorem shifted_detection_of_coefficient
    (μ : Weight s) (hμ : Antitone μ) (v : V)
    (hv : IsHighestWeightVector h (minusculePositiveAlgebra n)
      (minusculeRowWeight (fun i ↦ (μ i : ℂ))) v)
    (I : Finset (Fin s)) (hI : I.Nonempty) (hdeg : ∀ i ∈ I, μ i ≤ 1)
    {Usrc Wout : Type} [AddCommGroup Usrc] [Module ℂ Usrc]
    [AddCommGroup Wout] [Module ℂ Wout]
    (E : Usrc ≃ₗ[ℂ] V) (f : Usrc →ₗ[ℂ] Wout)
    (hc : ∃ p : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ, p.IsSymm ∧
      (∀ u : V, u ≠ 0 → 0 < (p u u).re) ∧
      (∀ X : g, ∀ u w : V,
        p (quaternionicCompactMatrixAction s η.action X u) w =
          p u (quaternionicCompactMatrixAction s η.action (compactSymplecticAdjoint X) w)) ∧
      ∃ l : Wout →ₗ[ℂ] ℂ, ∀ u : Usrc, l (f u) = p v (E u)) :
    QuaternionicShiftedMovingDetected n m η μ I (f.comp E.symm.toLinearMap) := by
  obtain ⟨p, hs, hp, ha, l, hl⟩ := hc
  apply originalCompactType_exists_nonzero_moving_evaluation n m η μ hμ v hv I hI hdeg
    (f.comp E.symm.toLinearMap) p hs hp ha l
  intro u
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply] using hl (E.symm u)

local notation "A₀" => quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "D" => originalQuaternionicCompactWeightData (s + m) s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m (quaternionicResidualRegularParameters s)
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m (quaternionicResidualRegularParameters s)
local notation "r" => (quaternionicLieCentralizerRestriction (s + m) s H).hom
local notation "Z" μ => quaternionicResidualOrdinarySymmetricCoefficient s m μ
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m
    (quaternionicResidualRegularParameters s)).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m _

attribute [local irreducible] TauCeti.GeneralLinear.coordinateHopfAlgebra

/-- Every nonzero original Frobenius map detects an irreducible constituent
of the canonical shifted highest weight under the actual moving trace. -/
theorem quaternionicResidualOrdinaryHom_detects_shifted_highest
    (δ : CompactType A₀) (μ : Weight s) (hμ : Antitone μ)
    (hδ : (D).IsHighestWeight δ (originalQuaternionicRowWeight (s + m) s (fun _ ↦ 0) μ))
    (E : (Fin δ.dim → ℂ) ≃ₗ[ℂ] V)
    (hE : ∀ (k : A →ₐ[ℂ] ℂ) (u : Fin δ.dim → ℂ),
      E (atPoint k δ.action u) =
        atPoint (k.comp (productCoordinateInr (quaternionicCompactCoordinateAlgebra (s + m))
          (quaternionicCompactCoordinateAlgebra s)).toAlgHom) η.action (E u))
    (v : V) (hv : IsHighestWeightVector h (minusculePositiveAlgebra n)
      (minusculeRowWeight (fun i ↦ (μ i : ℂ))) v)
    (I : Finset (Fin s)) (hI : I.Nonempty) (hdeg : ∀ i ∈ I, μ i ≤ 1) :
    letI := corestrictRationalComodule (r).toCoalgHom δ.action
    letI := (Z μ).coaction
    ∀ (f : Hom ℂ B (Fin δ.dim → ℂ) (Z μ).V), f ≠ 0 →
    QuaternionicShiftedMovingDetected n m η μ I (f.toLinearMap.comp E.symm.toLinearMap) := by
  letI := corestrictRationalComodule (r).toCoalgHom δ.action
  letI := (Z μ).coaction
  intro f hf
  exact shifted_detection_of_coefficient n m η μ hμ v hv I hI hdeg E f.toLinearMap
    (quaternionicResidualOrdinaryHom_highest_coefficient n m η δ μ hδ E hE v hv f hf)

end ClassicalFPP.SectionFive
