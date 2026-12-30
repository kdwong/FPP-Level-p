import AlgebraicFPP.Symplectic.FockQuadratic

noncomputable section
open Module
open scoped ComplexConjugate BigOperators Matrix
set_option autoImplicit false
set_option maxHeartbeats 200000
namespace ClassicalFPP.Oscillator

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type} [Fintype I] [DecidableEq I] {D : Type} [Fintype D] [DecidableEq D]
local notation "L" => I ⊕ I
local notation "M" => Matrix (I ⊕ I) (I ⊕ I) ℂ
local notation "G" => LieAlgebra.Symplectic.sp I ℂ
local notation "P" => MvPolynomial (I × D) ℂ
local notation "E" => Module.End ℂ (MvPolynomial (I × D) ℂ)


omit [Fintype D] [Fintype I] [DecidableEq D] [DecidableEq I] in
private theorem op_smul_lie (c : ℂ) (x y : E) : ⁅c • x, y⁆ = c • ⁅x,y⁆ := by
  rw [Ring.lie_def, Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]

omit [Fintype D] [Fintype I] [DecidableEq D] [DecidableEq I] in
private theorem op_lie_smul (c : ℂ) (x y : E) : ⁅x, c • y⁆ = c • ⁅x,y⁆ := by
  rw [Ring.lie_def, Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]

omit [Fintype D] [DecidableEq D] in
private theorem contract (a : D) (X : G) (k : L) :
    (∑ i, ∑ j, pairing X i j • (Matrix.J I ℂ j k • variableOp a i)) =
     ∑ i, X.val i k • variableOp a i := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [smul_smul, ← Finset.sum_smul]
  rw [← Matrix.mul_apply, pairing_mul]

omit [Fintype D] in
theorem quadratic_comm (a b : D) (X : G) (k : L) :
    ⁅quadratic a (pairing X), variableOp b k⁆ =
      if a = b then (2 : ℂ) • ∑ i, X.val i k • variableOp a i else 0 := by
  by_cases h : a = b
  · subst b
    simp only [quadratic, sum_lie, op_smul_lie, mul_commutator, variable_comm, if_true,
      mul_smul_comm, smul_mul_assoc, one_mul, mul_one, smul_add, Finset.sum_add_distrib,
      contract, two_smul]
    congr 1
    rw [Finset.sum_comm, ← contract a X k]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [pairing_symm X j i]
  simp only [quadratic, sum_lie, op_smul_lie, mul_commutator, variable_comm, if_neg h,
    mul_zero, zero_mul, add_zero, smul_zero, Finset.sum_const_zero]

theorem infinitesimal_comm (X : G) (b : D) (k : L) :
    ⁅infinitesimal D X, variableOp b k⁆ = ∑ i, X.val i k • variableOp b i := by
  simp only [infinitesimal, op_smul_lie, sum_lie, quadratic_comm, Fintype.sum_ite_eq',
    smul_smul, one_div, inv_mul_cancel₀ (two_ne_zero : (2:ℂ) ≠ 0), one_smul]

omit [DecidableEq I] in
private theorem swap_outer {A : Type} [AddCommMonoid A] (f : L → L → L → A) :
    ∑ i, ∑ j, ∑ k, f i j k = ∑ k, ∑ j, ∑ i, f i j k := by
  rw [Finset.sum_comm, Finset.sum_comm (f := fun k j ↦ ∑ i, f i j k)]
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.sum_comm

omit [DecidableEq I] in
private theorem distribute {T : Type} [Ring T] [Algebra ℂ T]
    (U : L → T) (A B : M) :
    (∑ i, ∑ j, B i j • ((∑ k, A k i • U k) * U j + U i * ∑ k, A k j • U k)) =
      ∑ i, ∑ j, (A * B + B * Aᵀ) i j • (U i * U j) := by
  simp only [Matrix.add_apply, add_smul, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_smul, Finset.sum_mul, Finset.mul_sum, smul_add, Finset.smul_sum,
    mul_smul_comm, smul_mul_assoc, smul_smul, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [swap_outer]
    simp only [mul_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

theorem infinitesimal_quadratic (X Y : G) (a : D) :
    ⁅infinitesimal D X, quadratic a (pairing Y)⁆ =
      quadratic a (pairing ⁅X,Y⁆) := by
  simp only [quadratic, lie_sum, op_lie_smul, commutator_mul, infinitesimal_comm,
    pairing_lie]
  exact distribute (variableOp a) X.val (pairing Y)

theorem infinitesimal_lie (X Y : G) :
    infinitesimal D ⁅X,Y⁆ = ⁅infinitesimal D X, infinitesimal D Y⁆ := by
  have he : ∑ a : D, quadratic a (pairing ⁅X,Y⁆) =
      ∑ a : D, ⁅infinitesimal D X, quadratic a (pairing Y)⁆ :=
    Finset.sum_congr rfl fun a _ ↦ (infinitesimal_quadratic X Y a).symm
  change (1/2 : ℂ) • ∑ a : D, quadratic a (pairing ⁅X,Y⁆) =
    ⁅infinitesimal D X, (1/2 : ℂ) • ∑ a : D, quadratic a (pairing Y)⁆
  rw [he, op_lie_smul, lie_sum]

/-- The polynomial oscillator representation with multiplicity indexed by D. -/
def oscillator (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] :
    LieAlgebra.Symplectic.sp I ℂ →ₗ⁅ℂ⁆ Module.End ℂ (MvPolynomial (I × D) ℂ) where
  toFun := infinitesimal D
  map_add' X Y := by
    have h : pairing (X+Y) = pairing X + pairing Y := by
      change -(X.val+Y.val) * Matrix.J I ℂ = _
      rw [neg_add, add_mul]
      rfl
    simp only [infinitesimal, h, quadratic, Matrix.add_apply, add_smul,
      Finset.sum_add_distrib, smul_add]
  map_smul' z X := by
    have h : pairing (z • X) = z • pairing X := by
      change -(z • X.val) * Matrix.J I ℂ = _
      rw [← smul_neg, smul_mul_assoc]
      rfl
    simp only [infinitesimal, h, quadratic, Matrix.smul_apply, smul_eq_mul, mul_smul,
      ← Finset.smul_sum, RingHom.id_apply]
    rw [smul_comm]
  map_lie' {X Y} := infinitesimal_lie X Y

end ClassicalFPP.Oscillator
