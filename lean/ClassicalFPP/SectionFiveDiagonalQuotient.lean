import ClassicalFPP.SectionFiveDiagonalPrefix
import ClassicalFPP.EigenvalueQuotient

/-! Diagonal prefix bounds for an inducing coefficient which is a quotient. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical BigOperators TensorProduct

namespace ClassicalFPP.SectionFive

variable {p q : ℕ}
local notation "g₁" => LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ
local notation "g₂" => LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ
local notation "h₁" => minusculeCartan (I := Fin (p + 1))
local notation "h₂" => minusculeCartan (I := Fin (q + 1))

/-- The diagonal torus bound holds in every equivariant quotient of the
restricted compact type. Thus Frobenius evaluation requires no choice of
a splitting or simultaneous eigenvector in the original compact type. -/
theorem diagonal_quotient_prefix_bounds
    {V W E : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup E] [Module ℂ E]
    [LieRingModule g₁ V] [LieModule ℂ g₁ V] [LieModule.IsIrreducible ℂ g₁ V]
    [LieRingModule g₂ W] [LieModule ℂ g₂ W] [LieModule.IsIrreducible ℂ g₂ W]
    (hqp : q + 1 ≤ p + 1)
    (ξ : Weight (p + 1)) (η lam : Weight (q + 1)) (v : V) (w : W)
    (hv : IsHighestWeightVector h₁ (minusculePositiveAlgebra p)
      (minusculeRowWeight (fun i ↦ (ξ i : ℂ))) v)
    (hw : IsHighestWeightVector h₂ (minusculePositiveAlgebra q)
      (minusculeRowWeight (fun i ↦ (η i : ℂ))) w)
    (T : ℕ → Module.End ℂ E) (f : V ⊗[ℂ] W →ₗ[ℂ] E)
    (hf : Function.Surjective f)
    (hcomm : ∀ j, j ≤ q + 1 → ∀ z,
      f (((LieModule.toEnd ℂ g₁ V (minusculePrefixElement (p + 1) j).val).rTensor W +
        (LieModule.toEnd ℂ g₂ W (minusculePrefixElement (q + 1) j).val).lTensor V) z) =
          T j (f z))
    (u : E) (hu : u ≠ 0)
    (hweight : ∀ j, j ≤ q + 1 →
      T j u = (∑ i : Fin (q + 1), if i.val < j then (lam i : ℂ) else 0) • u) :
    ∀ j, j ≤ q + 1 → prefixSum (fun i ↦ (lam i : ℤ)) j ≤
      prefixSum (fun i ↦ (ξ (Fin.castLE hqp i) : ℤ) + η i) j := by
  intro j hj
  obtain ⟨hA, hAbound⟩ := minuscule_prefix_spectral_bounds ξ v hv j
  obtain ⟨hB, hBbound⟩ := minuscule_prefix_spectral_bounds η w hw j
  have hs := eigenvalue_realPart_le_of_surjective _ (T j) _
    (tensor_sum_bounded_eigenspaces_eq_top _ _ _ _ hA hB hAbound hBbound)
    f hf (hcomm j hj) _ u hu (hweight j hj)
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

/-- The original compact norm comparison follows directly for every
equivariant quotient with a nonzero vector of the inducing weight. -/
theorem diagonal_quotient_cost_minimum
    {V W E : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup E] [Module ℂ E]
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
    (T : ℕ → Module.End ℂ E) (f : V ⊗[ℂ] W →ₗ[ℂ] E)
    (hf : Function.Surjective f)
    (hcomm : ∀ j, j ≤ q + 1 → ∀ z,
      f (((LieModule.toEnd ℂ g₁ V (minusculePrefixElement (p + 1) j).val).rTensor W +
        (LieModule.toEnd ℂ g₂ W (minusculePrefixElement (q + 1) j).val).lTensor V) z) =
          T j (f z))
    (u : E) (hu : u ≠ 0)
    (hweight : ∀ j, j ≤ q + 1 →
      T j u = (∑ i : Fin (q + 1), if i.val < j then (lam i : ℂ) else 0) • u) :
    (originalQuaternionicCompactWeightData (p + 1) (q + 1)).cost
        (originalQuaternionicRowWeight (p + 1) (q + 1) (0 : Weight (p + 1)) lam) ≤
      (originalQuaternionicCompactWeightData (p + 1) (q + 1)).cost
        (originalQuaternionicRowWeight (p + 1) (q + 1) ξ η) :=
  originalQuaternionic_residual_cost_minimum_of_le hqp ξ η lam hlam hbound
    (diagonal_quotient_prefix_bounds hqp ξ η lam v w hv hw T f hf hcomm u hu hweight)

end ClassicalFPP.SectionFive
