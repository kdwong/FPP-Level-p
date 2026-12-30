import ClassicalFPP.PairedMatrixSupport

/-! Decomposing a paired grading centralizer by sets of equal eigenvalues. -/
noncomputable section
open Matrix Langlands.RealCoveringGroups
open scoped Classical TensorProduct
namespace ClassicalFPP.CompactFactor
set_option autoImplicit false
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 750000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {J : Type} [Fintype J] [DecidableEq J]

/-- Projection of a matrix to the square indexed by a subset. -/
def cut (s : Set J) (X : Matrix J J ℂ) : Matrix J J ℂ :=
  fun i j ↦ if i ∈ s ∧ j ∈ s then X i j else 0

theorem cut_supported (s : Set J) (X : Matrix J J ℂ) : Supported s (cut s X) := by
  intro i j h
  by_contra hn
  exact h (if_neg hn)

theorem cut_skew {o : J → J} (ho : Function.Involutive o)
    {s : Set J} (hs : ∀ i, o i ∈ s ↔ i ∈ s)
    (X : skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o)) :
    cut s X.val ∈ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o) := by
  apply (mem_orthogonalPairingLieAlgebra_iff o ho _).mpr
  intro i j
  have he := (mem_orthogonalPairingLieAlgebra_iff o ho _).mp X.property i j
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [cut,hs,hi,hj,he]

theorem commute_diagonal_iff (X : Matrix J J ℂ) (d : J → ℂ) :
    ⁅X,diagonal d⁆ = 0 ↔ ∀ i j, X i j ≠ 0 → d i = d j := by
  rw [Ring.lie_def,sub_eq_zero]
  constructor
  · intro h i j hij
    have he := congrArg (fun M : Matrix J J ℂ ↦ M i j) h
    rw [mul_diagonal,diagonal_mul,mul_comm (d i)] at he
    exact (mul_left_cancel₀ hij he).symm
  intro h
  ext i j
  rw [mul_diagonal,diagonal_mul]
  by_cases he : X i j = 0
  · rw [he,mul_zero,zero_mul]
  rw [h _ _ he,mul_comm]

theorem cut_commute (s : Set J) {X : Matrix J J ℂ} {d : J → ℂ}
    (h : ⁅X,diagonal d⁆ = 0) : ⁅cut s X,diagonal d⁆ = 0 := by
  apply (commute_diagonal_iff _ _).mpr
  intro i j hn
  apply (commute_diagonal_iff _ _).mp h i j
  intro he
  exact hn (by simp [cut,he])

theorem cut_add_compl {s : Set J} {X : Matrix J J ℂ} {d : J → ℂ}
    (hs : ∀ i j, d i = d j → (i ∈ s ↔ j ∈ s))
    (h : ⁅X,diagonal d⁆ = 0) : cut s X + cut sᶜ X = X := by
  ext i j
  by_cases he : X i j = 0
  · simp [cut,he]
  have hj := hs i j ((commute_diagonal_iff _ _).mp h i j he)
  by_cases hi : i ∈ s
  · simp [cut,hi,hj.mp hi]
  simp [cut,hi,mt hj.mpr hi]

end ClassicalFPP.CompactFactor
