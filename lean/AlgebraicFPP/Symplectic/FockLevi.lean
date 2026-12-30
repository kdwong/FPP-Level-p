import AlgebraicFPP.Symplectic.FockLie
import AlgebraicFPP.Symplectic.FockEuler

noncomputable section
open Module
open scoped ComplexConjugate BigOperators Matrix
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace ClassicalFPP.Oscillator

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type} [Fintype I] [DecidableEq I] {D : Type} [Fintype D] [DecidableEq D]
local notation "L" => I ⊕ I
local notation "M" => Matrix (I ⊕ I) (I ⊕ I) ℂ
local notation "G" => LieAlgebra.Symplectic.sp I ℂ
local notation "P" => MvPolynomial (I × D) ℂ
local notation "E" => Module.End ℂ (MvPolynomial (I × D) ℂ)

local notation "N" => Matrix I I ℂ

theorem block_pairing {X : G} (A B C F : N)
    (h : X.val = Matrix.fromBlocks A B C F) :
    pairing X = Matrix.fromBlocks (-B) A (-F) C := by
  rw [pairing, h, neg_mul, Matrix.J, Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_neg]

omit [Fintype D] [DecidableEq D] [DecidableEq I] in
theorem quadratic_blocks (a : D) (A B C F : N) :
    quadratic a (Matrix.fromBlocks A B C F) =
      (∑ i, ∑ j, A i j • (create (i,a) * create (j,a))) +
      (∑ i, ∑ j, B i j • (create (i,a) * annihilate (j,a))) +
      ((∑ i, ∑ j, C i j • (annihilate (i,a) * create (j,a))) +
        ∑ i, ∑ j, F i j • (annihilate (i,a) * annihilate (j,a))) := by
  simp only [quadratic, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    variableOp, Finset.sum_add_distrib]
  exact add_add_add_comm _ _ _ _

omit [Fintype D] [Fintype I] in
theorem normal_order (a : D) (i j : I) :
    annihilate (i,a) * create (j,a) =
      create (j,a) * annihilate (i,a) + if i = j then (1 : E) else 0 := by
  have h := commutation (i,a) (j,a)
  rw [Ring.lie_def, sub_eq_iff_eq_add] at h
  simpa only [Prod.mk.injEq, and_true, add_comm] using h

omit [Fintype D] in
theorem quadratic_levi (a : D) {X : G} (A : N)
    (h : X.val = Matrix.fromBlocks A 0 0 (-Aᵀ)) :
    quadratic a (pairing X) =
      (2 : ℂ) • (∑ i, ∑ j, A i j • (create (i,a) * annihilate (j,a))) +
        A.trace • (1 : E) := by
  rw [block_pairing _ _ _ _ h, neg_zero, neg_neg, quadratic_blocks]
  simp only [Matrix.zero_apply, zero_smul, Finset.sum_const_zero, zero_add, add_zero,
    Matrix.transpose_apply, normal_order, smul_add, Finset.sum_add_distrib]
  have hs : (∑ i, ∑ j, A j i • (if i = j then (1 : E) else 0)) = A.trace • (1 : E) := by
    simp only [smul_ite, smul_zero, Fintype.sum_ite_eq, Matrix.trace, Matrix.diag_apply,
      Finset.sum_smul]
  rw [hs, ← add_assoc, two_smul]
  exact congrArg (· + A.trace • (1 : E)) (congrArg (_ + ·) Finset.sum_comm)

theorem oscillator_levi {X : G} (A : N)
    (h : X.val = Matrix.fromBlocks A 0 0 (-Aᵀ)) :
    oscillator I D X =
      (∑ a : D, ∑ i, ∑ j, A i j • (create (i,a) * annihilate (j,a))) +
        ((Fintype.card D : ℂ) / 2 * A.trace) • (1 : E) := by
  change infinitesimal D X = _
  simp only [infinitesimal, quadratic_levi _ A h, Finset.sum_add_distrib, ← Finset.smul_sum,
    Finset.sum_const, Finset.card_univ, smul_add]
  rw [smul_smul, one_div, inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul]
  congr 2
  ring

theorem lowest_levi {X : G} (A : N)
    (h : X.val = Matrix.fromBlocks A 0 0 (-Aᵀ)) :
    oscillator I D X 1 = ((Fintype.card D : ℂ) / 2 * A.trace) • (1 : P) := by
  rw [oscillator_levi A h]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    Module.End.mul_apply, annihilate_apply, MvPolynomial.pderiv_one, map_zero,
    smul_zero, Finset.sum_const_zero, zero_add, Module.End.one_apply]

theorem lowest_lower {X : G} (C : N)
    (h : X.val = Matrix.fromBlocks 0 0 C 0) :
    oscillator I D X 1 = (0 : P) := by
  change infinitesimal D X 1 = _
  simp only [infinitesimal, block_pairing _ _ _ _ h, neg_zero, quadratic_blocks,
    Matrix.zero_apply, zero_smul, Finset.sum_const_zero, zero_add,
    LinearMap.smul_apply, LinearMap.sum_apply, Module.End.mul_apply, annihilate_apply,
    MvPolynomial.pderiv_one, map_zero, smul_zero]

theorem levi_euler {X : G} (h : X.val = Matrix.fromBlocks (1 : N) 0 0 (-1)) :
    oscillator I D X = euler (I × D) +
      ((Fintype.card D : ℂ) / 2 * Fintype.card I) • (1 : E) := by
  rw [oscillator_levi (1 : N) (by simpa only [Matrix.transpose_one] using h),
    Matrix.trace_one]
  refine congrArg (· + _) ?_
  rw [euler, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.one_apply, ite_smul, zero_smul, one_smul, Fintype.sum_ite_eq]

end ClassicalFPP.Oscillator
