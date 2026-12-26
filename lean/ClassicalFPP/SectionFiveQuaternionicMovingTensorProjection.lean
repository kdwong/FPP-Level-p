import ClassicalFPP.SectionFiveQuaternionicDetectingRows
import ClassicalFPP.IndependentNegativeTensorCoordinate

/-! Nonvanishing of the actual simultaneous moving tensor in the prescribed Cartan summand. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct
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

private local instance movingTypeComodule :
    TauCeti.Comodule ℂ (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra (n + 1)) V := τ.action
private local instance movingTypeLieRingModule : LieRingModule g V :=
  LieRingModule.compLieHom V ((lieAction V).comp
    (quaternionicCompactDefiningLieEquiv (n + 1)).symm.toLieHom)
private local instance movingTypeLieModule : LieModule ℂ g V :=
  LieModule.compLieHom V ((lieAction V).comp
    (quaternionicCompactDefiningLieEquiv (n + 1)).symm.toLieHom)
private local instance movingDefiningLieRingModule : LieRingModule g E :=
  LieRingModule.compLieHom E minusculeDefiningLieHom
private local instance movingDefiningLieModule : LieModule ℂ g E :=
  LieModule.compLieHom E minusculeDefiningLieHom

/-- The canonical first-zero or last-one Cartan summand detects the full
signed tensor over any nonempty set of moving degrees zero and one. -/
theorem originalCompactType_exists_moving_tensor_projection
    {A : Type*} [DecidableEq A] (e : Fin (n + 1) ↪ A)
    (μ : Weight (n + 1)) (hμ : Antitone μ) (v : V)
    (hv : IsHighestWeightVector h (minusculePositiveAlgebra n)
      (minusculeRowWeight (fun j ↦ (μ j : ℂ))) v)
    (I : Finset (Fin (n + 1))) (hI : I.Nonempty)
    (hdeg : ∀ i ∈ I, μ i ≤ 1) :
    ∃ σ : Fin (n + 1) ⊕ Fin (n + 1),
      (Antitone (minusculeShift μ σ) ∧ ∀ j, 0 ≤ minusculeShift μ σ j) ∧
      (if ∃ i ∈ I, μ i = 1 then
        ∃ R, σ = .inr R ∧ μ R = 1 ∧ ∀ j, R < j → μ j ≠ 1
       else ∃ R, σ = .inl R ∧ μ R = 0 ∧ ∀ j, j < R → μ j ≠ 0) ∧
      ∃ t : V ⊗[ℂ] E, IsHighestWeightVector h (minusculePositiveAlgebra n)
        (minusculeRowWeight (fun j ↦ (μ j : ℂ)) + minusculeSignedWeight σ) t ∧
        LieModule.IsIrreducible ℂ g (LieSubmodule.lieSpan ℂ g {t}) ∧
        ∃ q : V ⊗[ℂ] E →ₗ[ℂ] V ⊗[ℂ] E,
          q.range = (LieSubmodule.lieSpan ℂ g {t}).toSubmodule ∧
          (∀ w ∈ LieSubmodule.lieSpan ℂ g {t}, q w = w) ∧
          (∀ X : g, ∀ w : V ⊗[ℂ] E, q ⁅X, w⁆ = ⁅X, q w⁆) ∧
          TensorProduct.map (LinearMap.id : (A ⊕ A → ℂ) →ₗ[ℂ] _) q
            (independentSignedTensorSum (K := ℂ) e I
              (fun i ↦ v ⊗ₜ[ℂ] Pi.single (.inr i) 1)
              (fun i ↦ v ⊗ₜ[ℂ] Pi.single (.inl i) 1)) ≠ 0 := by
  classical
  by_cases hone : ∃ i ∈ I, μ i = 1
  · obtain ⟨i, hi, hi1⟩ := hone
    have hone : ∃ j ∈ I, μ j = 1 := ⟨i, hi, hi1⟩
    obtain ⟨R, hR, hlast, t, ht, hirr, q, hqr, hqf, hql, hqn⟩ :=
      originalCompactType_exists_one_row_detector n τ μ hμ v hv ⟨i, hi1⟩
    refine ⟨.inr R, quaternionic_lower_last_one_admissible μ hμ R hR hlast,
      ?_, t, ht, hirr, q, hqr, hqf, hql, ?_⟩
    · rw [if_pos hone]
      exact ⟨R, rfl, hR, hlast⟩
    · exact independentSignedTensorSum_projection_ne_zero (K := ℂ) e I _ _ q i hi (hqn i hi1)
  · obtain ⟨i, hi⟩ := hI
    have hi0 : μ i = 0 := by
      have hle := hdeg i hi
      have hne : μ i ≠ 1 := fun he ↦ hone ⟨i, hi, he⟩
      omega
    obtain ⟨R, hR, hfirst, t, ht, hirr, q, hqr, hqf, hql, hqn⟩ :=
      originalCompactType_exists_zero_row_detector n τ μ hμ v hv ⟨i, hi0⟩
    refine ⟨.inl R, quaternionic_raise_first_zero_admissible μ hμ R hR hfirst,
      ?_, t, ht, hirr, q, hqr, hqf, hql, ?_⟩
    · rw [if_neg hone]
      exact ⟨R, rfl, hR, hfirst⟩
    · exact independentSignedTensorSum_projection_ne_zero_of_negative (K := ℂ)
        e I _ _ q i hi (hqn i hi0)

end ClassicalFPP.SectionFive
