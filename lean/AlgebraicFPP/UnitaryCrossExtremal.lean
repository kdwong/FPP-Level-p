import AlgebraicFPP.UnitaryAngularExtremal

/-! The two off-diagonal matrix units are extremal for both compact rows. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule UnitarySection UnitaryMatrixCoordinates.BlockInductionCoordinates
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q}
local notation "K" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "I" => Fin (p+q)
open UnitaryPieri BilinearCoefficient
local notation "M" => UnitaryMatrixLie p q
local notation "B₀" => ℂ ⊗[ℝ] A
local notation:max "Vᶜ" τ:arg => (Fin (CompactType.dim τ) → ℂ)
local notation "i₁" => (fun i : Fin p ↦ finSumFinEquiv (Sum.inl i : Fin p ⊕ Fin q))
local notation "i₂" => (fun i : Fin q ↦ finSumFinEquiv (Sum.inr i : Fin p ⊕ Fin q))

theorem bracket_diag (x : (I) → ℂ) (i j : I) :
    ⁅Matrix.diagonal x,Matrix.single i j (1:ℂ)⁆ =
      (x i - x j) • Matrix.single i j 1 := by
  rw [Ring.lie_def]
  ext a b
  rw [Matrix.sub_apply,diagonal_mul,mul_diagonal,Matrix.smul_apply,smul_eq_mul]
  by_cases h : i = a ∧ j = b
  · obtain ⟨rfl,rfl⟩ := h
    simp
  simp [Matrix.single_apply,h]

theorem cross_nonzero (u v : I) : Matrix.single u v (1:ℂ) ≠ 0 := by
  intro h
  have e := congrArg (fun X : M ↦ X u v) h
  simp at e

private theorem root_sum {n : ℕ} (z : Fin n → ℂ) (a : Fin n → ℝ) (i : Fin n) (s : ℝ) :
    (∑ k, ((((a k + if k = i then s else 0 : ℝ) : ℂ) - a k) * z k)) = (s : ℂ) * z i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ h
    simp [h]
  simp

private theorem root_difference {n : ℕ} (z : Fin n → ℂ) (a : Fin n → ℝ)
    (i : Fin n) (s : ℝ) :
    (∑ k, ((((a k - if k = i then s else 0 : ℝ) : ℂ) - a k) * z k)) = -(s : ℂ) * z i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ h
    simp [h]
  simp

private theorem single_bracket_zero (i j a b : Fin (p+q)) (h : j ≠ a) (h' : b ≠ i) :
    ⁅single i j (1:ℂ),single a b (1:ℂ)⁆ = 0 := by
  simp [Ring.lie_def,h,h']

theorem plus_extremal (μ : UnitaryWeight p q) (i : Fin p) (j : Fin q) :
    let w := Matrix.single (i₁ i) (i₂ j) (1:ℂ)
    RowExtremal (topBracket p q) μ.top (μ.shift .plus i j).top w ∧
    RowExtremal (bottomBracket p q) μ.bottom (μ.shift .plus i j).bottom w := by
  refine ⟨⟨cross_nonzero _ _,?_,?_⟩,⟨cross_nonzero _ _,?_,?_⟩⟩
  · intro z
    have h := block_diagonal_join z (fun _ : Fin q ↦ (0 : ℂ))
    rw [diagonal_zero] at h
    change ⁅unitaryBlockDiagonal (diagonal z) (0 : Matrix (Fin q) _ ℂ),Matrix.single (i₁ i) (i₂ j) (1:ℂ)⁆ = _
    rw [h,bracket_diag]
    simp only [UnitaryWeight.shift,↓reduceIte,
      if_neg (show UnitaryDirection.minus ≠ UnitaryDirection.plus by intro h'; cases h'),root_sum,Equiv.symm_apply_apply,
      Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,sub_zero,Complex.ofReal_one,one_mul]
  · intro a b hab
    change ⁅leftBlock p q (single a b 1),Matrix.single (i₁ i) (i₂ j) (1:ℂ)⁆ = 0 ∨ ⁅leftBlock p q (single b a 1),Matrix.single (i₁ i) (i₂ j) (1:ℂ)⁆ = 0
    by_cases h : b = i
    · subst b
      right
      rw [leftBlock_single]
      apply single_bracket_zero (p := p) (q := q) <;>
        simp only [ne_eq,Equiv.apply_eq_iff_eq] <;> simp [hab.ne]
    left
    rw [leftBlock_single]
    apply single_bracket_zero (p := p) (q := q) <;>
      simp only [ne_eq,Equiv.apply_eq_iff_eq] <;> simp [h]
  · intro z
    have h := block_diagonal_join (fun _ : Fin p ↦ (0 : ℂ)) z
    rw [diagonal_zero] at h
    change ⁅unitaryBlockDiagonal (0 : Matrix (Fin p) _ ℂ) (diagonal z),Matrix.single (i₁ i) (i₂ j) (1:ℂ)⁆ = _
    rw [h,bracket_diag]
    simp only [UnitaryWeight.shift,↓reduceIte,
      if_neg (show UnitaryDirection.minus ≠ UnitaryDirection.plus by intro h'; cases h'),root_difference,Equiv.symm_apply_apply,
      Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,zero_sub,Complex.ofReal_one,neg_one_mul]
  intro a b hab
  change ⁅rightBlock p q (single a b 1),Matrix.single (i₁ i) (i₂ j) (1:ℂ)⁆ = 0 ∨ ⁅rightBlock p q (single b a 1),Matrix.single (i₁ i) (i₂ j) (1:ℂ)⁆ = 0
  by_cases h : j = a
  · subst a
    right
    rw [rightBlock_single]
    apply single_bracket_zero (p := p) (q := q) <;>
      simp only [ne_eq,Equiv.apply_eq_iff_eq] <;> simp [hab.ne]
  left
  rw [rightBlock_single]
  apply single_bracket_zero (p := p) (q := q) <;>
    simp only [ne_eq,Equiv.apply_eq_iff_eq] <;> simp [h]

theorem minus_extremal (μ : UnitaryWeight p q) (i : Fin p) (j : Fin q) :
    let w := Matrix.single (i₂ j) (i₁ i) (1:ℂ)
    RowExtremal (topBracket p q) μ.top (μ.shift .minus i j).top w ∧
    RowExtremal (bottomBracket p q) μ.bottom (μ.shift .minus i j).bottom w := by
  refine ⟨⟨cross_nonzero _ _,?_,?_⟩,⟨cross_nonzero _ _,?_,?_⟩⟩
  · intro z
    have h := block_diagonal_join z (fun _ : Fin q ↦ (0 : ℂ))
    rw [diagonal_zero] at h
    change ⁅unitaryBlockDiagonal (diagonal z) (0 : Matrix (Fin q) _ ℂ),Matrix.single (i₂ j) (i₁ i) (1:ℂ)⁆ = _
    rw [h,bracket_diag]
    simp only [UnitaryWeight.shift,↓reduceIte,
      if_neg (show UnitaryDirection.minus ≠ UnitaryDirection.plus by intro h'; cases h'),root_sum,Equiv.symm_apply_apply,
      Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,sub_zero,Complex.ofReal_neg,Complex.ofReal_one,zero_sub,neg_one_mul]
  · intro a b hab
    change ⁅leftBlock p q (single a b 1),Matrix.single (i₂ j) (i₁ i) (1:ℂ)⁆ = 0 ∨ ⁅leftBlock p q (single b a 1),Matrix.single (i₂ j) (i₁ i) (1:ℂ)⁆ = 0
    by_cases h : i = a
    · subst a
      right
      rw [leftBlock_single]
      apply single_bracket_zero (p := p) (q := q) <;>
        simp only [ne_eq,Equiv.apply_eq_iff_eq] <;> simp [hab.ne]
    left
    rw [leftBlock_single]
    apply single_bracket_zero (p := p) (q := q) <;>
      simp only [ne_eq,Equiv.apply_eq_iff_eq] <;> simp [h]
  · intro z
    have h := block_diagonal_join (fun _ : Fin p ↦ (0 : ℂ)) z
    rw [diagonal_zero] at h
    change ⁅unitaryBlockDiagonal (0 : Matrix (Fin p) _ ℂ) (diagonal z),Matrix.single (i₂ j) (i₁ i) (1:ℂ)⁆ = _
    rw [h,bracket_diag]
    simp only [UnitaryWeight.shift,↓reduceIte,
      if_neg (show UnitaryDirection.minus ≠ UnitaryDirection.plus by intro h'; cases h'),root_difference,Equiv.symm_apply_apply,
      Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,zero_sub,Complex.ofReal_neg,Complex.ofReal_one,sub_zero,neg_neg,one_mul]
  intro a b hab
  change ⁅rightBlock p q (single a b 1),Matrix.single (i₂ j) (i₁ i) (1:ℂ)⁆ = 0 ∨ ⁅rightBlock p q (single b a 1),Matrix.single (i₂ j) (i₁ i) (1:ℂ)⁆ = 0
  by_cases h : b = j
  · subst b
    right
    rw [rightBlock_single]
    apply single_bracket_zero (p := p) (q := q) <;>
      simp only [ne_eq,Equiv.apply_eq_iff_eq] <;> simp [hab.ne]
  left
  rw [rightBlock_single]
  apply single_bracket_zero (p := p) (q := q) <;>
    simp only [ne_eq,Equiv.apply_eq_iff_eq] <;> simp [h]

end UnitaryMatrixCoordinates

end ClassicalFPP
