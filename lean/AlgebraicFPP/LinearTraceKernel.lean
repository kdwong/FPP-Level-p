import SharedGK.Modules.Basic
import AlgebraicFPP.LinearTracelessDiagonal

noncomputable section
open LieAlgebra LieModule Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing

variable {g I : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  [Fintype I] [DecidableEq I] {C : PositiveCartan g}

namespace MatrixRealization
variable (M : MatrixRealization g I)

include M in
/-- The off-diagonal matrix units and the differences of diagonal
matrix units span the kernel of the trace. -/
theorem contains_trace_kernel (X : Matrix I I ℂ) (h : X.trace = 0) :
    ∃ x, M.φ x = X := by
  obtain ⟨a,ha⟩ := M.exists_diagonal X.diag h
  let Y := X - Matrix.diagonal X.diag
  have hy : Y ∈ M.φ.toLinearMap.range := by
    rw [Matrix.matrix_eq_sum_single Y]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hij : i = j
    · subst j
      exact ⟨0,by simp [Y]⟩
    obtain ⟨x,hx⟩ := M.units i j hij
    refine ⟨Y i j • x,?_⟩
    change M.φ (Y i j • x) = _
    rw [map_smul,hx,Matrix.smul_single,smul_eq_mul,mul_one]
  obtain ⟨b,hb⟩ := hy
  change M.φ b = X - Matrix.diagonal X.diag at hb
  exact ⟨b + a, by rw [map_add,hb,ha,sub_add_cancel]⟩

/-- The normalized trace is the linear character taking the value one
on the scalar identity of the full linear Lie algebra. -/
def traceCharacter : Matrix I I ℂ →ₗ⁅ℂ⁆ ℂ where
  toFun X := X.trace / Fintype.card I
  map_add' X Y := by simp only [Matrix.trace_add,add_div]
  map_smul' c X := by simp [mul_div_assoc]
  map_lie' {X Y} := by
    rw [Ring.lie_def,Ring.lie_def,Matrix.trace_sub,Matrix.trace_mul_comm X Y,
      sub_self,zero_div,mul_comm,sub_self]

variable [Nonempty I]

@[simp] theorem traceCharacter_one : traceCharacter (1 : Matrix I I ℂ) = 1 := by
  change Matrix.trace (1 : Matrix I I ℂ) / Fintype.card I = 1
  rw [Matrix.trace_one,div_self (by exact_mod_cast Fintype.card_ne_zero)]

def tracelessPart : Matrix I I ℂ →ₗ⁅ℂ⁆ Matrix I I ℂ where
  toFun X := X - traceCharacter X • 1
  map_add' X Y := by rw [map_add,add_smul]; abel
  map_smul' c X := by simp only [map_smul,smul_sub,smul_smul,smul_eq_mul,RingHom.id_apply]
  map_lie' {X Y} := by
    rw [traceCharacter.map_lie,Ring.lie_def (traceCharacter X),mul_comm,sub_self,zero_smul,sub_zero]
    rw [Ring.lie_def,Ring.lie_def,sub_mul,sub_mul,mul_sub,mul_sub,mul_sub,mul_sub]
    simp only [smul_mul_assoc,mul_smul_comm,one_mul,mul_one,smul_smul]
    rw [mul_comm (traceCharacter X)]
    abel

@[simp] theorem trace_tracelessPart (X : Matrix I I ℂ) : (tracelessPart X).trace = 0 := by
  change (X - (X.trace / Fintype.card I) • (1 : Matrix I I ℂ)).trace = 0
  rw [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,
    div_mul_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero),sub_self]

end MatrixRealization
end ClassicalFPP.SectionNine
