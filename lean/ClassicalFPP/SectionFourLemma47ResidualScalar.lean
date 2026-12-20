import ClassicalFPP.SectionFourLemma47Dominance

/-! The infinitesimal character on the residual scalar block. -/

noncomputable section

open LieAlgebra LieModule
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
local notation "I" => Fin (n + 1)
local notation "M" => Matrix I I ℂ
local notation "D" => matrixDiagonalLie (n + 1)
local notation "χ" β => matrixRowWeight (n + 1) (fun i ↦ ((β i : ℤ) : ℂ))

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  [LieRingModule (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) V]
  [LieModule ℂ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) V]

theorem lemma47_matrixUnit_weightShift (β : I → ℤ) (v : V)
    (hv : ∀ H : D, ⁅(H : M), v⁆ = (χ β) H • v) (i j : I) :
    let γ : I → ℤ := fun l ↦ β l + ((if l = i then 1 else 0) - (if l = j then 1 else 0))
    ∀ H : D, ⁅(H : M), ⁅Matrix.single i j (1 : ℂ), v⁆⁆ =
      (χ γ) H • ⁅Matrix.single i j (1 : ℂ), v⁆ := by
  dsimp only
  let γ : I → ℤ := fun l ↦ β l + ((if l = i then 1 else 0) - (if l = j then 1 else 0))
  intro H
  have h : (χ γ) H = (χ β) H + matrixDiagonalDifference (n + 1) i j H := by
    dsimp only [γ, matrixDiagonalDifference_apply]
    change (∑ l, ((β l + ((if l = i then 1 else 0) - (if l = j then 1 else 0)) : ℤ) : ℂ) *
      H.val l l) = (∑ l, (β l : ℂ) * H.val l l) + (H.val i i - H.val j j)
    simp only [Int.cast_add, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero,
      add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [leibniz_lie, matrixDiagonal_lie_single, hv, smul_lie, lie_smul, h, add_smul, add_comm]

/-- A root operator pointing into a maximal coordinate annihilates
the diagonal weight vector. -/
theorem lemma47_maximal_coordinate_matrixUnit_annihilates (A : ℤ)
    (hA : ∀ γ : I → ℤ, ∀ v : V, v ≠ 0 →
      (∀ H : D, ⁅(H : M), v⁆ = (χ γ) H • v) → ∀ l, γ l ≤ A)
    (β : I → ℤ) (v : V) (hv : ∀ H : D, ⁅(H : M), v⁆ = (χ β) H • v)
    (i j : I) (hij : i ≠ j) (hi : β i = A) :
    ⁅Matrix.single i j (1 : ℂ), v⁆ = 0 := by
  by_contra hne
  let γ : I → ℤ := fun l ↦ β l + ((if l = i then 1 else 0) - (if l = j then 1 else 0))
  have hc : γ i ≤ A := hA γ _ hne (lemma47_matrixUnit_weightShift β v hv i j) i
  have he : γ i = A + 1 := by
    change β i + ((if i = i then 1 else 0) - (if i = j then 1 else 0)) = A + 1
    rw [hi, if_pos rfl, if_neg hij, sub_zero]
  rw [he] at hc
  omega

omit [LieModule ℂ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) V] in
private theorem matrixUnit_diagonal_action (β : I → ℤ) (v : V)
    (hv : ∀ H : D, ⁅(H : M), v⁆ = (χ β) H • v) (i : I) :
    ⁅Matrix.single i i (1 : ℂ), v⁆ = (β i : ℂ) • v := by
  let H : D := matrixDiagonalParameter (n + 1) (Pi.single i 1)
  have he : H.val = (Matrix.single i i (1 : ℂ)) := by
    change Matrix.diagonal (Pi.single i (1 : ℂ)) = _
    ext u t
    by_cases h : u = t
    · subst t
      simp [Matrix.single_apply, Pi.single_apply, eq_comm]
    · have hn : i = u → i ≠ t := fun hu ht ↦ h (hu.symm.trans ht)
      simpa [Matrix.diagonal_apply_ne _ h, Matrix.single_apply] using hn
  have hweight : (χ β) H = (β i : ℂ) := by
    change (∑ l, (β l : ℂ) * Matrix.diagonal (Pi.single i (1 : ℂ) : I → ℂ) l l) = _
    simp [Pi.single_apply, mul_ite]
  have h := hv H
  rw [hweight, he] at h
  exact h

/-- If a matrix is supported on coordinates on which a weight takes
its maximal value $A$, its action on that vector is $A$ times the trace. -/
theorem lemma47_maximal_block_scalar_action (A : ℤ)
    (hA : ∀ γ : I → ℤ, ∀ v : V, v ≠ 0 →
      (∀ H : D, ⁅(H : M), v⁆ = (χ γ) H • v) → ∀ l, γ l ≤ A)
    (β : I → ℤ) (v : V) (hv : ∀ H : D, ⁅(H : M), v⁆ = (χ β) H • v)
    (X : M) (hX : ∀ i j, X i j ≠ 0 → β i = A) :
    ⁅X, v⁆ = ((A : ℂ) * X.trace) • v := by
  have he (i j : I) : ⁅Matrix.single i j (X i j), v⁆ =
      (if j = i then (A : ℂ) * X i i else 0) • v := by
    have hs : Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : ℂ) := by simp
    rw [hs, smul_lie]
    by_cases hx : X i j = 0
    · rw [hx, zero_smul]
      by_cases hj : j = i
      · subst j
        rw [if_pos rfl, hx, mul_zero, zero_smul]
      · rw [if_neg hj, zero_smul]
    · have hi := hX i j hx
      by_cases hj : j = i
      · subst j
        rw [if_pos rfl, matrixUnit_diagonal_action β v hv, hi, smul_smul, mul_comm]
      · rw [if_neg hj, lemma47_maximal_coordinate_matrixUnit_annihilates A hA β v hv i j (Ne.symm hj) hi,
          smul_zero, zero_smul]
  nth_rw 1 [Matrix.matrix_eq_sum_single X]
  simp only [sum_lie, he, ← Finset.sum_smul]
  congr 1
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.trace, Matrix.diag, Finset.mul_sum]

end ClassicalFPP.SectionFour
