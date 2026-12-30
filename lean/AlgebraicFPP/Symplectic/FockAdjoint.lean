import AlgebraicFPP.Symplectic.FockQuadratic
import AlgebraicFPP.Symplectic.FockForm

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

/-- The factors in the adjunction between multiplication and differentiation. -/
def scale : L → ℂ
  | Sum.inl _ => 1 / 2
  | Sum.inr _ => 2

omit [DecidableEq I] [DecidableEq D] in
theorem variable_adjoint (a : D) (i : L) (p q : P) :
    form (variableOp a i p) q =
      scale i * form p (variableOp a (Sum.swap i) q) := by
  cases i with
  | inl i => exact create_adjoint (i,a) p q
  | inr i => exact annihilate_adjoint (i,a) p q

/-- Reality of the coefficient matrix after the Cayley transform. -/
def IsReal (X : G) : Prop :=
  ∀ i j : L, conj (pairing X i j) * scale i * scale j =
    -pairing X (Sum.swap j) (Sum.swap i)

omit [DecidableEq D] in
theorem real_adjoint_summand (a : D) {X : G} (h : IsReal X)
    (i j : L) (p q : P) :
    form ((pairing X i j • (variableOp a i * variableOp a j) : E) p) q =
      -form p ((pairing X (Sum.swap j) (Sum.swap i) •
        (variableOp a (Sum.swap j) * variableOp a (Sum.swap i)) : E) q) := by
  simp only [LinearMap.smul_apply, Module.End.mul_apply, map_smulₛₗ,
    smul_eq_mul, variable_adjoint, RingHom.id_apply]
  rw [← mul_assoc, ← mul_assoc, h i j, neg_mul]

omit [DecidableEq D] in
theorem real_quadratic (a : D) {X : G} (h : IsReal X) (p q : P) :
    form (quadratic a (pairing X) p) q = -form p (quadratic a (pairing X) q) := by
  simp only [quadratic, LinearMap.sum_apply, map_sum, real_adjoint_summand a h,
    ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  apply Fintype.sum_equiv (Equiv.sumComm I I)
  intro i
  apply Fintype.sum_equiv (Equiv.sumComm I I)
  intro j
  rfl

omit [DecidableEq D] in
theorem real_infinitesimal {X : G} (h : IsReal X) (p q : P) :
    form (infinitesimal D X p) q = -form p (infinitesimal D X q) := by
  simp only [infinitesimal, LinearMap.smul_apply, LinearMap.sum_apply, map_smulₛₗ,
    map_sum, map_div₀, map_one, map_ofNat, smul_eq_mul, real_quadratic _ h,
    Finset.sum_neg_distrib, mul_neg]

end ClassicalFPP.Oscillator
