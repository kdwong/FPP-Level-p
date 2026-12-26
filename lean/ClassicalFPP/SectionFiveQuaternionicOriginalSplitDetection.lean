import ClassicalFPP.SectionFiveQuaternionicMovingTensorProjection
import ClassicalFPP.SectionFiveQuaternionicSplitTensor
import ClassicalFPP.SectionFiveQuaternionicMovingBlockLevi
import ClassicalFPP.IndependentSignedTensorNormalization

/-! Nonvanishing of the actual simultaneous moving tensor in the prescribed Cartan summand. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ) (τ : CompactType (quaternionicCompactCoordinateAlgebra (n + 1)))
local notation "g" => LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ
local notation "h" => minusculeCartan (I := Fin (n + 1))
local notation "V" => (Fin τ.dim → ℂ)
local notation "E" => (Fin (n + 1) ⊕ Fin (n + 1) → ℂ)

private local instance splitDetectingTypeComodule :
    TauCeti.Comodule ℂ (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra (n + 1)) V := τ.action
private local instance splitDetectingTypeLieRingModule : LieRingModule g V :=
  LieRingModule.compLieHom V ((lieAction V).comp
    (quaternionicCompactDefiningLieEquiv (n + 1)).symm.toLieHom)
private local instance splitDetectingTypeLieModule : LieModule ℂ g V :=
  LieModule.compLieHom V ((lieAction V).comp
    (quaternionicCompactDefiningLieEquiv (n + 1)).symm.toLieHom)
private local instance splitDetectingDefiningLieRingModule : LieRingModule g E :=
  LieRingModule.compLieHom E minusculeDefiningLieHom
private local instance splitDetectingDefiningLieModule : LieModule ℂ g E :=
  LieModule.compLieHom E minusculeDefiningLieHom

/-- The prescribed irreducible Cartan summand detects the tensor of the
original real split direction over every nonempty moving set. -/
theorem originalCompactType_exists_original_split_tensor_projection
    (m : ℕ)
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
          TensorProduct.map
            (LinearMap.id : (Fin (n + 1 + m) ⊕ Fin (n + 1 + m) → ℂ) →ₗ[ℂ] _) q
            (TensorProduct.map LinearMap.id ((TensorProduct.mk ℂ V E) v)
              (quaternionicResidualSplitTensor (n + 1) m
                (quaternionicMovingLineParameters I))) ≠ 0 := by
  classical
  obtain ⟨σ, hσ, hchoice, t, ht, hirr, q, hqr, hqf, hql, hn⟩ :=
    originalCompactType_exists_moving_tensor_projection n τ (Fin.castAddEmb m)
      μ hμ v hv I hI hdeg
  refine ⟨σ, hσ, hchoice, t, ht, hirr, q, hqr, hqf, hql, ?_⟩
  have hn' := (independentSignedTensorSum_projection_ne_zero_scale_negative_iff
    (K := ℂ) (Fin.castAddEmb m) I
    (fun i ↦ v ⊗ₜ[ℂ] Pi.single (.inr i) 1)
    (fun i ↦ v ⊗ₜ[ℂ] Pi.single (.inl i) 1) q (-1)
    (neg_ne_zero.mpr one_ne_zero)).mpr hn
  have heq : TensorProduct.map LinearMap.id ((TensorProduct.mk ℂ V E) v)
      (quaternionicResidualSplitTensor (n + 1) m
        (quaternionicMovingLineParameters I)) =
      independentSignedTensorSum (K := ℂ) (Fin.castAddEmb m) I
        (fun i ↦ v ⊗ₜ[ℂ] Pi.single (.inr i) 1)
        (fun i ↦ (-1 : ℂ) • (v ⊗ₜ[ℂ] Pi.single (.inl i) 1)) := by
    have hinsert (a : Fin (n + 1 + m) ⊕ Fin (n + 1 + m) → ℂ) (b : E) :
        TensorProduct.map LinearMap.id ((TensorProduct.mk ℂ V E) v) (a ⊗ₜ[ℂ] b) =
          a ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] b) := rfl
    dsimp only [quaternionicResidualSplitTensor, independentSignedTensorSum]
    simp only [map_sum, map_smul, map_add, hinsert, neg_one_smul,
      TensorProduct.tmul_neg, sub_neg_eq_add, Fin.castAddEmb_apply,
      quaternionicMovingLineParameters, apply_ite Complex.ofReal,
      Complex.ofReal_one, Complex.ofReal_zero, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_mem_eq]
    apply Finset.sum_congr rfl
    intro i hi
    let a : Fin (n + 1 + m) ⊕ Fin (n + 1 + m) → ℂ := Pi.single (.inl (i.castAdd m)) 1
    let b : Fin (n + 1 + m) ⊕ Fin (n + 1 + m) → ℂ := Pi.single (.inr (i.castAdd m)) 1
    let c : V ⊗[ℂ] E := v ⊗ₜ[ℂ] Pi.single (.inl i) 1
    let d : V ⊗[ℂ] E := v ⊗ₜ[ℂ] Pi.single (.inr i) 1
    change a ⊗ₜ[ℂ] d + b ⊗ₜ[ℂ] c = a ⊗ₜ[ℂ] d - b ⊗ₜ[ℂ] ((-1 : ℂ) • c)
    rw [neg_one_smul ℂ c, TensorProduct.tmul_neg, sub_neg_eq_add]

  rw [heq]
  exact hn'

end ClassicalFPP.SectionFive
