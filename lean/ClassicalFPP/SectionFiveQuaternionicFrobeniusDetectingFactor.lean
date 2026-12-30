import ClassicalFPP.SectionFiveQuaternionicFrobeniusMovingDetection
import ClassicalFPP.SectionFiveQuaternionicZeroLeftFactor

/-! Construction of the detecting factor from the original lowest compact type. -/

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

section PositiveFactor
variable (a b : ℕ)
private local instance : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin a) (Fin (b + 1)))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin a) (Fin (b + 1)))) :=
  isKilling_complexification
private local instance : AddCommGroup (originalQuaternionicSymplecticCartanPair a (b + 1)).k := inferInstance
private local instance : Module ℂ (originalQuaternionicSymplecticCartanPair a (b + 1)).k := inferInstance

/-- The established trivial-factor theorem for every positive first rank. -/
theorem originalQuaternionic_zero_left_factor_of_pos (ha : 0 < a)
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra a (b + 1)))
    (μ : Weight (b + 1))
    (hδ : (originalQuaternionicCompactWeightData a (b + 1)).IsHighestWeight δ
      (originalQuaternionicRowWeight a (b + 1) (fun _ ↦ 0) μ)) :
    ∃ η : CompactType (quaternionicCompactCoordinateAlgebra (b + 1)),
      OriginalCompactTypeHighest b η (minusculeRowWeight (fun i ↦ (μ i : ℂ))) ∧
        ∃ E : (Fin δ.dim → ℂ) ≃ₗ[ℂ] (Fin η.dim → ℂ),
          ∀ (k : (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra a (b + 1)) →ₐ[ℂ] ℂ)
            (u : Fin δ.dim → ℂ),
            E (atPoint k δ.action u) =
              atPoint (k.comp (productCoordinateInr (quaternionicCompactCoordinateAlgebra a)
                (quaternionicCompactCoordinateAlgebra (b + 1))).toAlgHom) η.action (E u) := by
  cases a with
  | zero => omega
  | succ p => exact originalQuaternionic_zero_left_factor p b δ μ hδ
end PositiveFactor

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

local notation "A₀" => quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "D" => originalQuaternionicCompactWeightData (s + m) s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m (quaternionicResidualRegularParameters s)
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m (quaternionicResidualRegularParameters s)
local notation "r" => (quaternionicLieCentralizerRestriction (s + m) s H).hom
local notation "Z" μ => quaternionicResidualOrdinarySymmetricCoefficient s m μ
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))) :=
  isKilling_complexification
private local instance : IsKilling ℂ (originalQuaternionicSymplecticCartanPair (s + m) s).k :=
  originalQuaternionicCompact_isKilling (s + m) s
private local instance : AddCommGroup (originalQuaternionicSymplecticCartanPair (s + m) s).k := inferInstance
private local instance : Module ℂ (originalQuaternionicSymplecticCartanPair (s + m) s).k := inferInstance
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m (quaternionicResidualRegularParameters s)).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m (quaternionicResidualRegularParameters s)

attribute [local irreducible] TauCeti.GeneralLinear.coordinateHopfAlgebra

/-- The negative factor and its detecting constituent are constructed from
an original compact type of weight (0 | μ). Neither a positive form nor a
coefficient functional is assumed. The factor identification is uniform in
all nonzero actual Frobenius maps. -/
theorem quaternionicResidualOrdinaryHom_exists_detecting_factor
    (δ : CompactType A₀) (μ : Weight s) (hμ : Antitone μ)
    (hδ : (D).IsHighestWeight δ (originalQuaternionicRowWeight (s + m) s (fun _ ↦ 0) μ))
    (I : Finset (Fin s)) (hI : I.Nonempty) (hdeg : ∀ i ∈ I, μ i ≤ 1) :
    ∃ (η : CompactType (quaternionicCompactCoordinateAlgebra s))
      (E : (Fin δ.dim → ℂ) ≃ₗ[ℂ] (Fin η.dim → ℂ)),
      (∀ (k : A →ₐ[ℂ] ℂ) (u : Fin δ.dim → ℂ),
        E (atPoint k δ.action u) =
          atPoint (k.comp (productCoordinateInr (quaternionicCompactCoordinateAlgebra (s + m))
            (quaternionicCompactCoordinateAlgebra s)).toAlgHom) η.action (E u)) ∧
      (letI := corestrictRationalComodule (r).toCoalgHom δ.action
       letI := (Z μ).coaction
       ∀ (f : Hom ℂ B (Fin δ.dim → ℂ) (Z μ).V), f ≠ 0 →
         QuaternionicShiftedMovingDetected n m η μ I (f.toLinearMap.comp E.symm.toLinearMap)) := by
  let hfactor := originalQuaternionic_zero_left_factor_of_pos (s + m) n (by omega) δ μ hδ
  let η := hfactor.choose
  have hη := hfactor.choose_spec.1
  let E := hfactor.choose_spec.2.choose
  have hE := hfactor.choose_spec.2.choose_spec
  let v := hη.choose
  have hv := hη.choose_spec
  refine ⟨η, E, hE, ?_⟩
  letI := corestrictRationalComodule (r).toCoalgHom δ.action
  letI := (Z μ).coaction
  intro f hf
  exact quaternionicResidualOrdinaryHom_detects_shifted_highest n m η δ μ hμ hδ
    E hE v hv I hI hdeg f hf

end ClassicalFPP.SectionFive
