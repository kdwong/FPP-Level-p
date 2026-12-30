import ClassicalFPP.PairedMatrixEnvelope

/-! Matrix support and orthogonal direct sums. -/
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

namespace Supported

variable {s t : Set J} {X Y : Matrix J J ℂ}

theorem zero (s : Set J) : Supported s (0 : Matrix J J ℂ) :=
  fun _ _ h ↦ (h rfl).elim

theorem add (h : Supported s X) (h' : Supported s Y) : Supported s (X+Y) := by
  intro i j he
  by_cases hx : X i j = 0
  · exact h' i j (by simpa only [Matrix.add_apply,hx,zero_add] using he)
  exact h i j hx

theorem smul (h : Supported s X) (a : ℂ) : Supported s (a • X) := by
  intro i j he
  exact h i j (fun hz ↦ he (by rw [Matrix.smul_apply,hz,smul_zero]))

theorem sub (h : Supported s X) (h' : Supported s Y) : Supported s (X-Y) := by
  rw [sub_eq_add_neg,← neg_one_smul ℂ Y]
  exact h.add (h'.smul _)

theorem sum {ι : Type} (S : Finset ι) (f : ι → Matrix J J ℂ)
    (h : ∀ i ∈ S, Supported s (f i)) : Supported s (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero s
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem mul (h : Supported s X) (h' : Supported s Y) : Supported s (X*Y) := by
  intro i j he
  rw [Matrix.mul_apply] at he
  obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  exact ⟨(h _ _ (left_ne_zero_of_mul hk)).1,(h' _ _ (right_ne_zero_of_mul hk)).2⟩

theorem lie (h : Supported s X) (h' : Supported s Y) : Supported s ⁅X,Y⁆ := by
  rw [Ring.lie_def]
  exact (h.mul h').sub (h'.mul h)

theorem mul_zero (h : Supported s X) (h' : Supported t Y) (hd : Disjoint s t) : X * Y = 0 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_contra hn
  exact Set.disjoint_left.mp hd (h i k (left_ne_zero_of_mul hn)).2
    (h' k j (right_ne_zero_of_mul hn)).1

theorem lie_zero (h : Supported s X) (h' : Supported t Y) (hd : Disjoint s t) : ⁅X,Y⁆ = 0 := by
  rw [Ring.lie_def,h.mul_zero h' hd,h'.mul_zero h hd.symm,sub_zero]

end Supported

end ClassicalFPP.CompactFactor
