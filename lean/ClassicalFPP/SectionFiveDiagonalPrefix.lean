import ClassicalFPP.SectionFiveCompactPrefix
import ClassicalFPP.SectionFiveResidualNorm
import ClassicalFPP.TensorEigenvalueBound

/-! Diagonal compact restrictions and the full norm comparison in Proposition 5.2. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical BigOperators TensorProduct

namespace ClassicalFPP.SectionFive

/-- Truncating a row after its first `s` entries preserves every prefix
of length at most `s`. -/
theorem prefixSum_castLE {a s j : ℕ} (hsa : s ≤ a) (hj : j ≤ s) (d : Fin a → ℤ) :
    prefixSum (fun i : Fin s ↦ d (Fin.castLE hsa i)) j = prefixSum d j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hsa
  unfold prefixSum
  rw [Fin.sum_univ_add]
  have ht : (∑ i : Fin m, if (i.natAdd s).val < j then d (i.natAdd s) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact if_neg (by simp only [Fin.val_natAdd]; omega)
  rw [ht, add_zero]
  rfl

variable {p q : ℕ}
local notation "g₁" => LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ
local notation "g₂" => LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ
local notation "h₁" => minusculeCartan (I := Fin (p + 1))
local notation "h₂" => minusculeCartan (I := Fin (q + 1))


/-- An actual diagonal weight vector in the tensor of the two compact
representations gives the prefix inequalities used in Proposition 5.2. -/
theorem diagonal_weight_prefix_bounds
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [LieRingModule g₁ V] [LieModule ℂ g₁ V] [LieModule.IsIrreducible ℂ g₁ V]
    [LieRingModule g₂ W] [LieModule ℂ g₂ W] [LieModule.IsIrreducible ℂ g₂ W]
    (hqp : q + 1 ≤ p + 1)
    (ξ : Weight (p + 1)) (η lam : Weight (q + 1)) (v : V) (w : W)
    (hv : IsHighestWeightVector h₁ (minusculePositiveAlgebra p)
      (minusculeRowWeight (fun i ↦ (ξ i : ℂ))) v)
    (hw : IsHighestWeightVector h₂ (minusculePositiveAlgebra q)
      (minusculeRowWeight (fun i ↦ (η i : ℂ))) w)
    (u : V ⊗[ℂ] W) (hu : u ≠ 0)
    (hdiag : ∀ j, j ≤ q + 1 →
      ((LieModule.toEnd ℂ g₁ V (minusculePrefixElement (p + 1) j).val).rTensor W +
        (LieModule.toEnd ℂ g₂ W (minusculePrefixElement (q + 1) j).val).lTensor V) u =
          (∑ i : Fin (q + 1), if i.val < j then (lam i : ℂ) else 0) • u) :
    ∀ j, j ≤ q + 1 → prefixSum (fun i ↦ (lam i : ℤ)) j ≤
      prefixSum (fun i ↦ (ξ (Fin.castLE hqp i) : ℤ) + η i) j := by
  intro j hj
  obtain ⟨hA, hAbound⟩ := minuscule_prefix_spectral_bounds ξ v hv j
  obtain ⟨hB, hBbound⟩ := minuscule_prefix_spectral_bounds η w hw j
  have hs := tensor_sum_eigenvalue_realPart_le _ _ _ _ hA hB hAbound hBbound
    _ u hu (hdiag j hj)
  simp only [Complex.re_sum, apply_ite Complex.re, Complex.natCast_re, Complex.zero_re] at hs
  have hint : prefixSum (fun i ↦ (lam i : ℤ)) j ≤
      prefixSum (fun i ↦ (ξ i : ℤ)) j + prefixSum (fun i ↦ (η i : ℤ)) j := by
    dsimp only [prefixSum]
    exact_mod_cast hs
  rw [← prefixSum_castLE hqp hj (fun i ↦ (ξ i : ℤ))] at hint
  convert hint using 1
  simp only [prefixSum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

private local instance (a s : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (SectionSix.signaturePlaneSign (Fin a) (Fin s))) :=
  quaternionicSymplecticRealLie_isKilling _ (SectionSix.signaturePlaneSign_square (Fin a) (Fin s))

private local instance (a s : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (SectionSix.signaturePlaneSign (Fin a) (Fin s))) :=
  isKilling_complexification

/-- The diagonal compact weight bound and the original norm identity give
the lowest-norm assertion of Proposition 5.2 for every such occurring weight.
The prefix inequalities are conclusions of the preceding theorem. -/
theorem diagonal_weight_cost_minimum
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [LieRingModule g₁ V] [LieModule ℂ g₁ V] [LieModule.IsIrreducible ℂ g₁ V]
    [LieRingModule g₂ W] [LieModule ℂ g₂ W] [LieModule.IsIrreducible ℂ g₂ W]
    (hqp : q + 1 ≤ p + 1)
    (ξ : Weight (p + 1)) (η lam : Weight (q + 1))
    (hlam : Antitone lam) (hbound : ∀ i, lam i ≤ 2 * ((p + 1) - (q + 1)) + 1)
    (v : V) (w : W)
    (hv : IsHighestWeightVector h₁ (minusculePositiveAlgebra p)
      (minusculeRowWeight (fun i ↦ (ξ i : ℂ))) v)
    (hw : IsHighestWeightVector h₂ (minusculePositiveAlgebra q)
      (minusculeRowWeight (fun i ↦ (η i : ℂ))) w)
    (u : V ⊗[ℂ] W) (hu : u ≠ 0)
    (hdiag : ∀ j, j ≤ q + 1 →
      ((LieModule.toEnd ℂ g₁ V (minusculePrefixElement (p + 1) j).val).rTensor W +
        (LieModule.toEnd ℂ g₂ W (minusculePrefixElement (q + 1) j).val).lTensor V) u =
          (∑ i : Fin (q + 1), if i.val < j then (lam i : ℂ) else 0) • u) :
    (originalQuaternionicCompactWeightData (p + 1) (q + 1)).cost
        (originalQuaternionicRowWeight (p + 1) (q + 1) (0 : Weight (p + 1)) lam) ≤
      (originalQuaternionicCompactWeightData (p + 1) (q + 1)).cost
        (originalQuaternionicRowWeight (p + 1) (q + 1) ξ η) :=
  originalQuaternionic_residual_cost_minimum_of_le hqp ξ η lam hlam hbound
    (diagonal_weight_prefix_bounds hqp ξ η lam v w hv hw u hu hdiag)

end ClassicalFPP.SectionFive
