import ClassicalFPP.SphericalActiveDiagonalFunctional
import ClassicalFPP.SphericalActiveSkewPart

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


variable (ρ : Matrix T T ℂ → Matrix T T ℂ) (h₀ : ρ 0 = 0)

include h₀ in
/-- The indicated column receives no contribution from the upper part
of the skew completion of a matrix unit. -/
theorem skew_column (a b t : J) :
    skewPart ρ (single a b 1) t b = if t = a then (if b.1 < a.1 then 1 else 0) else 0 := by
  have zero (h : t.1 < b.1) : entry (single a b 1) b.1 t.1 = 0 := by
    ext i j
    have hne : (t.1,j) ≠ b := by
      intro hb
      have aux := congrArg (fun q : J ↦ q.1) hb
      exact h.ne aux
    simp [entry,Matrix.single_apply,hne,Ne.symm hne]
  by_cases ht : t = a
  · subst t
    by_cases h : a.1 < b.1
    · simp [skewPart,h,zero h,h₀,not_lt_of_ge h.le]
    · simp [skewPart,h]
  · by_cases h : t.1 < b.1
    · simp [skewPart,h,zero h,h₀,ht]
    · simp [skewPart,h,ht,Ne.symm ht,Matrix.single_apply]

include h₀ in
theorem skew_diagonal_bracket (c : I → ℂ) (a b : J) (X : Full) :
    diagonalFunctional T c ⁅skewPart ρ (single a b 1), single b a 1 * X⁆ =
      if b.1 < a.1 then (c a.1 - c b.1) * X a a else 0 := by
  let W : Full := skewPart ρ (single a b 1)
  let C := scalarBlocks T c
  rw [diagonalFunctional_lie,← Matrix.mul_assoc,Matrix.trace_mul_cycle,
    Matrix.trace_mul_comm _ (single b a 1),Matrix.trace_single_mul,one_smul]
  change (X * (C * W - W * C)) a b = _
  rw [Matrix.mul_apply,Finset.sum_eq_single a]
  · simp only [C,W,Matrix.sub_apply,scalarBlocks,Matrix.diagonal_mul,Matrix.mul_diagonal,
      skew_column ρ h₀, if_true]
    split <;> ring
  · intro t _ h
    simp [C,W,scalarBlocks,Matrix.diagonal_mul,Matrix.mul_diagonal,skew_column ρ h₀,h]
  · simp

end ClassicalFPP.SectionNine.ActiveBlock
