import ClassicalFPP.PairedMatrixTrace

/-! Products of opposite and of disjoint paired matrix units. -/
noncomputable section
open Matrix Langlands.RealCoveringGroups
namespace ClassicalFPP
set_option autoImplicit false
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 470000
set_option maxRecDepth 2200

variable {J : Type} [Fintype J] [DecidableEq J]
  (o : J → J) (ho : Function.Involutive o)
local notation "R" => orthogonalPairingRootVector o ho
local notation "S" i:arg j:arg => (Matrix.single i j (1 : ℂ) : Matrix J J ℂ)

theorem paired_product_zero (i j k l : J) (h₁ : j ≠ k) (h₂ : j ≠ o l)
    (h₃ : o i ≠ k) (h₄ : o i ≠ o l) :
    (R i j).val * (R k l).val = 0 := by
  change (S i j - S (o j) (o i)) * (S k l - S (o l) (o k)) = 0
  simp [Matrix.sub_mul,Matrix.mul_sub,h₁,h₂,h₃,h₄]

theorem paired_product_opposite (i j : J) (h : j ≠ o i) :
    (R i j).val * (R j i).val = S i i + S (o j) (o j) := by
  change (S i j - S (o j) (o i)) * (S j i - S (o i) (o j)) = _
  simp [Matrix.sub_mul,Matrix.mul_sub,h,h.symm]

theorem paired_opposite_triple (i j : J) (h : j ≠ o i) :
    (R i j).val * (R j i).val * (R i j).val = (R i j).val := by
  have ht : i ≠ o j := by
    intro e
    exact h (by rw [e,ho])
  rw [paired_product_opposite o ho _ _ h]
  change (S i i + S (o j) (o j)) * (S i j - S (o j) (o i)) =
    S i j - S (o j) (o i)
  rw [Matrix.mul_sub,Matrix.add_mul,Matrix.add_mul]
  simp [ht,ht.symm]

theorem paired_opposite_trace (i j : J) (h : j ≠ o i) :
    ((R i j).val * (R j i).val).trace = 2 := by
  rw [paired_product_opposite o ho _ _ h]
  simp [one_add_one_eq_two]

end ClassicalFPP
