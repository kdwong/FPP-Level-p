import ClassicalFPP.SectionFiveQuaternionicOriginalMovingDetection
import ClassicalFPP.SectionFiveQuaternionicHighestProductDetection

/-! Original product highest types detected by the simultaneous moving trace. -/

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

local notation "E₁" => (Fin (s + m) ⊕ Fin (s + m) → ℂ)

/-- An actual compact type of the original product has the first-box positive
weight, the canonical shifted negative weight, and nonzero moving evaluation. -/
def QuaternionicProductMovingDetected (μ : Weight s) (I : Finset (Fin s))
    {W : Type} [AddCommGroup W] [Module ℂ W] (f : V →ₗ[ℂ] W) : Prop :=
    ∃ σ : Fin s ⊕ Fin s,
      (Antitone (minusculeShift μ σ) ∧ ∀ j, 0 ≤ minusculeShift μ σ j) ∧
      (if ∃ i ∈ I, μ i = 1 then
        ∃ R, σ = .inr R ∧ μ R = 1 ∧ ∀ j, R < j → μ j ≠ 1
       else ∃ R, σ = .inl R ∧ μ R = 0 ∧ ∀ j, j < R → μ j ≠ 0) ∧
      ∃ θ : CompactType A₀,
        (D).IsHighestWeight θ
          (originalQuaternionicCompactWeightEquiv (s + m) s
            (minusculeSignedWeight (.inl (⟨0, by omega⟩ : Fin (s + m))),
              minusculeRowWeight (fun j ↦ (μ j : ℂ)) + minusculeSignedWeight σ)) ∧
        (letI := θ.action
         letI := productRationalTensor (quaternionicCompactBlockDefining (s + m))
           (TauCeti.Comodule.tensor ℂ B V E)
         ∃ G : Hom ℂ A (Fin θ.dim → ℂ) (E₁ ⊗[ℂ] (V ⊗[ℂ] E)),
           (quaternionicMovingTensorEvaluation s m I f).comp G.toLinearMap ≠ 0)

/-- The detected negative constituent and the defining positive factor
construct the corresponding ORIGINAL product compact type. -/
theorem quaternionicRationalMovingDetected_exists_product_type
    (μ : Weight s) (I : Finset (Fin s))
    {W : Type} [AddCommGroup W] [Module ℂ W] (f : V →ₗ[ℂ] W)
    (hd : QuaternionicRationalMovingDetected n m τ μ I f) :
    QuaternionicProductMovingDetected n m τ μ I f := by
  obtain ⟨σ, hσ, hc, ρ, hρ, F, _, hn⟩ := hd
  letI := ρ.action
  obtain ⟨θ, hθ, G, hne⟩ := originalQuaternionic_exists_highest_product_detection
    (s + m) n (by omega) ρ _ hρ (TauCeti.Comodule.tensor ℂ B V E) F
    (quaternionicMovingTensorEvaluation s m I f) hn
  exact ⟨σ, hσ, hc, θ, hθ, G, hne⟩

/-- For every original lowest type (0 | μ) and every nonzero actual inducing
map, the original product contains a compact detecting type with the exact
first-box and canonical signed shifted highest weights. -/
theorem quaternionicResidualOrdinaryHom_exists_product_moving_type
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
         QuaternionicProductMovingDetected n m η μ I (f.toLinearMap.comp e.symm.toLinearMap)) := by
  let hfactor := quaternionicResidualOrdinaryHom_exists_rational_moving_type n m δ μ hμ hδ I hI hdeg
  let η := hfactor.choose
  let e := hfactor.choose_spec.choose
  have hE := hfactor.choose_spec.choose_spec.1
  have hd := hfactor.choose_spec.choose_spec.2
  refine ⟨η, e, hE, ?_⟩
  letI := corestrictRationalComodule (r).toCoalgHom δ.action
  letI := (Z μ).coaction
  intro f hf
  exact quaternionicRationalMovingDetected_exists_product_type n m η μ I
    (f.toLinearMap.comp e.symm.toLinearMap) (hd f hf)

end ClassicalFPP.SectionFive
