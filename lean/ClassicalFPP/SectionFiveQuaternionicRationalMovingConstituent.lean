import ClassicalFPP.SectionFiveQuaternionicBlockHighestConstituent
import ClassicalFPP.SectionFiveQuaternionicFrobeniusMovingDetection
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! The detected highest constituent is an original rational compact type. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 200000

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing
/-- A surjective parametrization of a subspace preserves nonzero tensor evaluation. -/
theorem tensorEvaluation_nonzero_of_range
    {P U C W : Type} [AddCommGroup P] [Module ℂ P] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup C] [Module ℂ C] [AddCommGroup W] [Module ℂ W]
    (S : Submodule ℂ U) (F : C →ₗ[ℂ] U) (hrange : F.range = S)
    (φ : P ⊗[ℂ] U →ₗ[ℂ] W)
    (hne : φ.comp (TensorProduct.map (LinearMap.id : P →ₗ[ℂ] P) S.subtype) ≠ 0) :
    φ.comp (TensorProduct.map (LinearMap.id : P →ₗ[ℂ] P) F) ≠ 0 := by
  have hmem (u : C) : F u ∈ S := by
    rw [← hrange]
    exact ⟨u, rfl⟩
  let r : C →ₗ[ℂ] S := F.codRestrict S hmem
  have hr : Function.Surjective r := by
    intro u
    have hu : u.val ∈ F.range := hrange.symm ▸ u.property
    obtain ⟨v, hv⟩ := hu
    exact ⟨v, Subtype.ext hv⟩
  have he : (TensorProduct.map (LinearMap.id : P →ₗ[ℂ] P) S.subtype).comp
      (TensorProduct.map (LinearMap.id : P →ₗ[ℂ] P) r) =
      TensorProduct.map (LinearMap.id : P →ₗ[ℂ] P) F := by
    apply TensorProduct.ext'
    intro x u
    rfl
  intro hz
  apply hne
  have hsurj : Function.Surjective (TensorProduct.map (LinearMap.id : P →ₗ[ℂ] P) r) :=
    TensorProduct.map_surjective (fun x ↦ ⟨x, rfl⟩) hr
  apply (LinearMap.cancel_right hsurj).mp
  rw [LinearMap.comp_assoc, he, hz, LinearMap.zero_comp]

variable (n : ℕ) (τ : CompactType (quaternionicCompactCoordinateAlgebra (n + 1)))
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


/-- Nonzero evaluation on the generated highest constituent is nonzero on
an injective rational compact embedding with the same highest weight. -/
theorem originalCompactBlockHighest_nonzero_evaluation
    {P W : Type} [AddCommGroup P] [Module ℂ P] [AddCommGroup W] [Module ℂ W]
    (χ : Module.Dual ℂ h) (t : V ⊗[ℂ] E)
    (ht : IsHighestWeightVector h (minusculePositiveAlgebra n) χ t)
    (φ : P ⊗[ℂ] (V ⊗[ℂ] E) →ₗ[ℂ] W)
    (hne : φ.comp (TensorProduct.map (LinearMap.id : P →ₗ[ℂ] P)
      (LieSubmodule.lieSpan ℂ g {t}).toSubmodule.subtype) ≠ 0) :
    ∃ ρ : CompactType (quaternionicCompactCoordinateAlgebra s),
      OriginalCompactTypeHighest n ρ χ ∧
      (letI := ρ.action
       ∃ F : Hom ℂ B (Fin ρ.dim → ℂ) (V ⊗[ℂ] E),
         Function.Injective F.toLinearMap ∧
         φ.comp (TensorProduct.map (LinearMap.id : P →ₗ[ℂ] P) F.toLinearMap) ≠ 0) := by
  obtain ⟨ρ, hρ, F, hF, hrange⟩ := originalCompactBlockHighest_exists_embedding n τ χ t ht
  letI := ρ.action
  exact ⟨ρ, hρ, F, hF, tensorEvaluation_nonzero_of_range
    (LieSubmodule.lieSpan ℂ g {t}).toSubmodule F.toLinearMap hrange φ hne⟩

/-- The canonical shifted constituent detected by the original moving trace
is realized by an actual rational compact intertwiner. -/
theorem quaternionicShiftedMovingDetected_exists_rational_type
    (m : ℕ) (μ : Weight s) (I : Finset (Fin s))
    {W : Type} [AddCommGroup W] [Module ℂ W] (f : V →ₗ[ℂ] W)
    (hd : QuaternionicShiftedMovingDetected n m τ μ I f) :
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
               (LinearMap.id : (Fin (s + m) ⊕ Fin (s + m) → ℂ) →ₗ[ℂ] _) F.toLinearMap) ≠ 0) := by
  obtain ⟨σ, hσ, hc, t, ht, _, hn⟩ := hd
  obtain ⟨ρ, hρ, F, hF, hne⟩ := originalCompactBlockHighest_nonzero_evaluation n τ
    _ t ht (quaternionicMovingTensorEvaluation s m I f) hn
  exact ⟨σ, hσ, hc, ρ, hρ, F, hF, hne⟩

end ClassicalFPP.SectionFive
