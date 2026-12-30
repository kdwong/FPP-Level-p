import ClassicalFPP.SphericalActiveSums
import ClassicalFPP.SphericalMomentsDiagonalGrading

noncomputable section
open scoped Classical
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 560000
namespace ClassicalFPP.SectionNine.ActiveBlock

attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]
local notation "I" => Fin (n+1)
local notation "J" => Fin (n+1) × T
local notation "Small" => Matrix T T ℂ
local notation "PairMat" => Matrix (T ⊕ T) (T ⊕ T) ℂ
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ


open SphericalMoments

/-- Projection onto one diagonal summand. -/
def axis (T : Type) [DecidableEq T] (j : I) :
    Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ :=
  Matrix.diagonal fun x ↦ if x.1 = j then 1 else 0

/-- Projection onto the sum of the two active summands. -/
def pairAxis (T : Type) [DecidableEq T] (i : Fin n) :
    Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ :=
  axis T i.castSucc + axis T i.succ

/-- The difference of the two active projections is the grading element. -/
def direction (T : Type) [DecidableEq T] (i : Fin n) :
    Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ :=
  axis T i.castSucc - axis T i.succ

theorem axis_bracket (j : I) (X : Full) (a b : J) :
    ⁅axis T j,X⁆ a b =
      ((if a.1 = j then (1 : ℂ) else 0) - (if b.1 = j then 1 else 0)) * X a b := by
  rw [Ring.lie_def,axis,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
  ring

theorem axis_trace (j : I) (X : Full) :
    Matrix.trace (X * axis T j) = ∑ t : T, X (j,t) (j,t) := by
  rw [axis,Matrix.trace,Fintype.sum_prod_type]
  simp [Matrix.mul_diagonal,ite_mul,mul_ite]

theorem diagonal_trace (X : Full) (j : I) :
    diagonal X j = Matrix.trace (X * axis T j) / (Fintype.card T : ℂ) := by
  rw [axis_trace]
  rfl

theorem axis_compress_left (i : Fin n) :
    compress i (axis T i.castSucc) = Matrix.fromBlocks (1 : Small) 0 0 0 := by
  have hn : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  ext a b
  cases a <;> cases b <;>
    simp [compress_apply,slot_left,slot_right,axis,Matrix.diagonal_apply,Matrix.one_apply,
      Matrix.fromBlocks,hn,hn.symm,Prod.mk.injEq]

theorem axis_compress_right (i : Fin n) :
    compress i (axis T i.succ) = Matrix.fromBlocks (0 : Small) 0 0 1 := by
  have hn : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  ext a b
  cases a <;> cases b <;>
    simp [compress_apply,slot_left,slot_right,axis,Matrix.diagonal_apply,Matrix.one_apply,
      Matrix.fromBlocks,hn,hn.symm,Prod.mk.injEq]

theorem direction_compress (i : Fin n) :
    compress i (direction T i) = diagonalGrading T := by
  rw [direction,map_sub,axis_compress_left,axis_compress_right,sub_eq_add_neg,
    Matrix.fromBlocks_neg,Matrix.fromBlocks_add,neg_zero,add_zero,add_zero,zero_add]
  <;> rfl

theorem pairAxis_compress (i : Fin n) : compress i (pairAxis T i) = 1 := by
  rw [pairAxis,map_add,axis_compress_left,axis_compress_right,Matrix.fromBlocks_add,
    add_zero,add_zero,zero_add,Matrix.fromBlocks_one]

theorem axis_supported {i : Fin n} {j : I} (h : j = i.castSucc ∨ j = i.succ) :
    Supported i (axis T j) := by
  intro a b hab
  by_cases h₁ : a = b
  · subst b
    have he : a.1 = j := by
      by_contra hn
      exact hab (by simp [axis,hn])
    have ha : a ∈ Set.range (slot i) := by
      rcases h with h|h
      · exact ⟨.inl a.2,Prod.ext (he.trans h).symm rfl⟩
      · exact ⟨.inr a.2,Prod.ext (he.trans h).symm rfl⟩
    exact ⟨ha,ha⟩
  exact False.elim (hab (by simp [axis,Matrix.diagonal_apply,h₁]))

theorem direction_supported (i : Fin n) : Supported i (direction T i) := by
  intro a b h
  by_cases ha : axis T i.castSucc a b = 0
  · apply axis_supported (i := i) (T := T) (j := i.succ) (.inr rfl) a b
    intro hb
    exact h (by rw [direction,Matrix.sub_apply,ha,hb,sub_zero])
  exact axis_supported (i := i) (T := T) (j := i.castSucc) (.inl rfl) a b ha

theorem pairAxis_supported (i : Fin n) : Supported i (pairAxis T i) := by
  intro a b h
  by_cases ha : axis T i.castSucc a b = 0
  · apply axis_supported (i := i) (T := T) (j := i.succ) (.inr rfl) a b
    intro hb
    exact h (by rw [pairAxis,Matrix.add_apply,ha,hb,add_zero])
  exact axis_supported (i := i) (T := T) (j := i.castSucc) (.inl rfl) a b ha
end ClassicalFPP.SectionNine.ActiveBlock
