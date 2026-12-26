import ClassicalFPP.SectionSixRootChambers
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.TypeBMatrixRootSystem
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.TypeDMatrixRootSystem

/-! Half-sums computed from the actual orthogonal matrix Cartan roots. -/

noncomputable section
open Module LieAlgebra Langlands.RootData Langlands.ClassicalAndExceptionalGroups
open scoped Classical BigOperators
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

theorem orthogonal_halfSum_of_rootSetD
    {n : ℕ} {V A : Type*} [AddCommGroup V] [Module ℝ V] [Fintype A]
    (e : Basis (Fin n) ℝ V) (h : Fin n → ℝ) (hanti : StrictAnti h) (hpos : ∀ i, 0 < h i)
    (r : A ↪ V) (hr : Set.range r = rootSetD e) :
    (1 / 2 : ℝ) • ∑ α ∈ Finset.univ.filter
      (fun α ↦ 0 < orthogonalWeightFunctional e h (r α)), r α =
      ∑ i : Fin n, ((n - (i.val + 1) : ℕ) : ℝ) • e i := by
  let S := Finset.univ.filter (fun α : A ↦ 0 < orthogonalWeightFunctional e h (r α))
  have himage : S.image r = orthogonalPositiveLongRoots e := by
    ext v
    simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mem_orthogonalPositiveLongRoots_iff e h hanti hpos]
    constructor
    · rintro ⟨α, hp, rfl⟩
      exact ⟨hr ▸ Set.mem_range_self α, hp⟩
    · rintro ⟨hv, hp⟩
      obtain ⟨α, rfl⟩ := hr.symm ▸ hv
      exact ⟨α, hp, rfl⟩
  rw [← orthogonalLongRho_eq e]
  unfold orthogonalLongRho
  rw [← himage, Finset.sum_image (fun x _ y _ he ↦ r.injective he)]

theorem orthogonal_halfSum_of_rootSetB
    {n : ℕ} {V A : Type*} [AddCommGroup V] [Module ℝ V] [Fintype A]
    (e : Basis (Fin n) ℝ V) (h : Fin n → ℝ) (hanti : StrictAnti h) (hpos : ∀ i, 0 < h i)
    (r : A ↪ V) (hr : Set.range r = rootSetB e) :
    (1 / 2 : ℝ) • ∑ α ∈ Finset.univ.filter
      (fun α ↦ 0 < orthogonalWeightFunctional e h (r α)), r α =
      ∑ i : Fin n, (((n - (i.val + 1) : ℕ) : ℝ) + 1 / 2) • e i := by
  let S := Finset.univ.filter (fun α : A ↦ 0 < orthogonalWeightFunctional e h (r α))
  have himage : S.image r = orthogonalPositiveShortRoots e ∪ orthogonalPositiveLongRoots e := by
    ext v
    simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mem_orthogonalPositiveShortLongRoots_iff e h hanti hpos]
    constructor
    · rintro ⟨α, hp, rfl⟩
      exact ⟨hr ▸ Set.mem_range_self α, hp⟩
    · rintro ⟨hv, hp⟩
      obtain ⟨α, rfl⟩ := hr.symm ▸ hv
      exact ⟨α, hp, rfl⟩
  rw [← orthogonalShortLongRho_eq e]
  unfold orthogonalShortLongRho
  rw [← himage, Finset.sum_image (fun x _ y _ he ↦ r.injective he)]

def orthogonalRegularHeight (n : ℕ) (i : Fin n) : ℝ := (n : ℝ) - i.val

theorem orthogonalRegularHeight_positive (n : ℕ) : ∀ i, 0 < orthogonalRegularHeight n i := by
  intro i
  apply sub_pos.mpr
  exact_mod_cast i.isLt

theorem orthogonalRegularHeight_strictAnti (n : ℕ) : StrictAnti (orthogonalRegularHeight n) := by
  intro i j hij
  dsimp [orthogonalRegularHeight]
  have he : (i.val : ℝ) < j.val := by exact_mod_cast hij
  linarith

def typeDPositiveCartanElement (n : ℕ) : typeDDiagonalCartan (ι := Fin n) :=
  typeDDiagonalLinearEquiv (orthogonalRegularHeight n)

def typeBPositiveCartanElement (n : ℕ) : typeBDiagonalCartan (ι := Fin n) :=
  typeBDiagonalLinearEquiv (orthogonalRegularHeight n)

attribute [local instance] isCartanSubalgebra_typeDDiagonalCartan
  isTriangularizable_typeDDiagonalCartan isCartanSubalgebra_typeBDiagonalCartan
  isTriangularizable_typeBDiagonalCartan

theorem typeD_actual_positive_halfSum (n : ℕ)
    [IsKilling ℝ (LieAlgebra.Orthogonal.typeD (Fin n) ℝ)] :
    (1 / 2 : ℝ) • ∑ α ∈ Finset.univ.filter
      (fun α : (typeDDiagonalCartan (ι := Fin n)).root ↦ 0 < α.val (typeDPositiveCartanElement n)),
        α.val.toLinear =
      ∑ i : Fin n, ((n - (i.val + 1) : ℕ) : ℝ) • typeDDiagonalDualBasis i := by
  let e := typeDDiagonalDualBasis (ι := Fin n)
  let P := IsKilling.rootSystem (typeDDiagonalCartan (ι := Fin n))
  have he : orthogonalWeightFunctional e (orthogonalRegularHeight n) =
      LinearMap.applyₗ (R := ℝ) (M := (typeDDiagonalCartan (ι := Fin n))) (typeDPositiveCartanElement n) := by
    apply e.ext
    intro i
    rw [orthogonalWeightFunctional_basis]
    change orthogonalRegularHeight n i = typeDDiagonalDualBasis i (typeDPositiveCartanElement n)
    rw [typeDDiagonalDualBasis_apply]
    change orthogonalRegularHeight n i =
      (Matrix.diagonal (Langlands.signedDiagonalCoordinate (orthogonalRegularHeight n))) (.inl i) (.inl i)
    rw [Matrix.diagonal_apply_eq]
    rfl
  have hr := orthogonal_halfSum_of_rootSetD e (orthogonalRegularHeight n)
    (orthogonalRegularHeight_strictAnti n) (orthogonalRegularHeight_positive n)
    P.root range_root_typeDDiagonalCartan
  rw [he] at hr
  exact hr

theorem typeB_actual_positive_halfSum (n : ℕ)
    [IsKilling ℝ (LieAlgebra.Orthogonal.typeB (Fin n) ℝ)] :
    (1 / 2 : ℝ) • ∑ α ∈ Finset.univ.filter
      (fun α : (typeBDiagonalCartan (ι := Fin n)).root ↦ 0 < α.val (typeBPositiveCartanElement n)),
        α.val.toLinear =
      ∑ i : Fin n, (((n - (i.val + 1) : ℕ) : ℝ) + 1 / 2) • typeBDiagonalDualBasis i := by
  let e := typeBDiagonalDualBasis (ι := Fin n)
  let P := IsKilling.rootSystem (typeBDiagonalCartan (ι := Fin n))
  have he : orthogonalWeightFunctional e (orthogonalRegularHeight n) =
      LinearMap.applyₗ (R := ℝ) (M := (typeBDiagonalCartan (ι := Fin n))) (typeBPositiveCartanElement n) := by
    apply e.ext
    intro i
    rw [orthogonalWeightFunctional_basis]
    change orthogonalRegularHeight n i = typeBDiagonalDualBasis i (typeBPositiveCartanElement n)
    rw [typeBDiagonalDualBasis_apply]
    change orthogonalRegularHeight n i =
      (Matrix.diagonal (typeBDiagonalCoordinate (orthogonalRegularHeight n))) (.inr (.inl i)) (.inr (.inl i))
    rw [Matrix.diagonal_apply_eq]
    rfl
  have hr := orthogonal_halfSum_of_rootSetB e (orthogonalRegularHeight n)
    (orthogonalRegularHeight_strictAnti n) (orthogonalRegularHeight_positive n)
    P.root range_root_typeBDiagonalCartan
  rw [he] at hr
  exact hr

end ClassicalFPP.SectionSix
