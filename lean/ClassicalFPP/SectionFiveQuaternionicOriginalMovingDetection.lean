import ClassicalFPP.SectionFiveQuaternionicFrobeniusDetectingFactor
import ClassicalFPP.SectionFiveQuaternionicRationalMovingConstituent

/-! Original rational detecting types for every nonzero quaternionic inducing map. -/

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

variable (n m : ℕ) (τ : CompactType (quaternionicCompactCoordinateAlgebra (n + 1)))
local notation "s" => n + 1
local notation "B" => ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra s
local notation "g" => LieAlgebra.Symplectic.sp (Fin s) ℂ
local notation "h" => minusculeCartan (I := Fin s)
local notation "V" => (Fin τ.dim → ℂ)
local notation "E" => (Fin s ⊕ Fin s → ℂ)
private local instance : TauCeti.Comodule ℂ B V := τ.action
private local instance : TauCeti.Comodule ℂ B E := quaternionicCompactBlockDefining s
private local instance : TauCeti.Comodule ℂ B (V ⊗[ℂ] E) := TauCeti.Comodule.tensor ℂ B V E
private local instance : LieRingModule g V := LieRingModule.compLieHom V
  ((lieAction V).comp (quaternionicCompactDefiningLieEquiv s).symm.toLieHom)
private local instance : LieModule ℂ g V := LieModule.compLieHom V
  ((lieAction V).comp (quaternionicCompactDefiningLieEquiv s).symm.toLieHom)
private local instance : LieRingModule g E := LieRingModule.compLieHom E minusculeDefiningLieHom
private local instance : LieModule ℂ g E := LieModule.compLieHom E minusculeDefiningLieHom


/-- The canonical signed shift is realized by an original rational compact
type on which the actual moving evaluation is nonzero. -/
def QuaternionicRationalMovingDetected (μ : Weight s) (I : Finset (Fin s))
    {W : Type} [AddCommGroup W] [Module ℂ W] (f : V →ₗ[ℂ] W) : Prop :=
    ∃ σ : Fin s ⊕ Fin s,
      (Antitone (minusculeShift μ σ) ∧ ∀ j, 0 ≤ minusculeShift μ σ j) ∧
      (if ∃ i ∈ I, μ i = 1 then
        ∃ R, σ = .inr R ∧ μ R = 1 ∧ ∀ j, R < j → μ j ≠ 1
       else ∃ R, σ = .inl R ∧ μ R = 0 ∧ ∀ j, j < R → μ j ≠ 0) ∧
      ∃ ρ : CompactType (quaternionicCompactCoordinateAlgebra s),
        OriginalCompactTypeHighest n ρ
          (minusculeRowWeight (fun j ↦ (μ j : ℂ)) + minusculeSignedWeight σ) ∧
        (letI := ρ.action
         ∃ F : Hom ℂ B (Fin ρ.dim → ℂ) (V ⊗[ℂ] E),
           Function.Injective F.toLinearMap ∧
           (quaternionicMovingTensorEvaluation s m I f).comp
             (TensorProduct.map
               (LinearMap.id : (Fin (s + m) ⊕ Fin (s + m) → ℂ) →ₗ[ℂ] _) F.toLinearMap) ≠ 0)

local notation "A₀" => quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "D" => originalQuaternionicCompactWeightData (s + m) s
local notation "B₀" => quaternionicResidualOrdinaryCompactCoordinates s m (quaternionicResidualRegularParameters s)
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m (quaternionicResidualRegularParameters s)
local notation "r" => (quaternionicLieCentralizerRestriction (s + m) s H).hom
local notation "Z" μ => quaternionicResidualOrdinarySymmetricCoefficient s m μ
private local instance : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))) :=
  isKilling_complexification
private local instance : IsKilling ℂ (originalQuaternionicSymplecticCartanPair (s + m) s).k :=
  originalQuaternionicCompact_isKilling (s + m) s
private local instance : AddCommGroup (originalQuaternionicSymplecticCartanPair (s + m) s).k := inferInstance
private local instance : Module ℂ (originalQuaternionicSymplecticCartanPair (s + m) s).k := inferInstance
private local instance : CommRing B₀ := inferInstance
private local instance : Algebra ℂ B₀ := inferInstance
private local instance : Module ℂ B₀ := Algebra.toModule
private local instance : HopfAlgebra ℂ B₀ := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m (quaternionicResidualRegularParameters s)).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m (quaternionicResidualRegularParameters s)
attribute [local irreducible] TauCeti.GeneralLinear.coordinateHopfAlgebra

/-- Starting with the original type of highest weight (0 | μ), construct its
negative factor and, for every nonzero actual Frobenius map, an original
rational compact detecting type. All auxiliary forms, highest vectors,
factor identifications, and nonzero coefficient identities are constructed. -/
theorem quaternionicResidualOrdinaryHom_exists_rational_moving_type
    (δ : CompactType A₀) (μ : Weight s) (hμ : Antitone μ)
    (hδ : (D).IsHighestWeight δ (originalQuaternionicRowWeight (s + m) s (fun _ ↦ 0) μ))
    (I : Finset (Fin s)) (hI : I.Nonempty) (hdeg : ∀ i ∈ I, μ i ≤ 1) :
    ∃ (η : CompactType (quaternionicCompactCoordinateAlgebra s))
      (e : (Fin δ.dim → ℂ) ≃ₗ[ℂ] (Fin η.dim → ℂ)),
      (∀ (k : A →ₐ[ℂ] ℂ) (u : Fin δ.dim → ℂ),
        e (atPoint k δ.action u) =
          atPoint (k.comp (productCoordinateInr (quaternionicCompactCoordinateAlgebra (s + m))
            (quaternionicCompactCoordinateAlgebra s)).toAlgHom) η.action (e u)) ∧
      (letI := corestrictRationalComodule (r).toCoalgHom δ.action
       letI := (Z μ).coaction
       ∀ (f : Hom ℂ B₀ (Fin δ.dim → ℂ) (Z μ).V), f ≠ 0 →
         QuaternionicRationalMovingDetected n m η μ I (f.toLinearMap.comp e.symm.toLinearMap)) := by
  let hfactor := quaternionicResidualOrdinaryHom_exists_detecting_factor n m δ μ hμ hδ I hI hdeg
  let η := hfactor.choose
  let e := hfactor.choose_spec.choose
  have hE := hfactor.choose_spec.choose_spec.1
  have hd := hfactor.choose_spec.choose_spec.2
  refine ⟨η, e, hE, ?_⟩
  letI := corestrictRationalComodule (r).toCoalgHom δ.action
  letI := (Z μ).coaction
  intro f hf
  exact quaternionicShiftedMovingDetected_exists_rational_type n η m μ I
    (f.toLinearMap.comp e.symm.toLinearMap) (hd f hf)

end ClassicalFPP.SectionFive
