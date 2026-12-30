import AlgebraicFPP.UnitaryDeterminantEvaluation
import AlgebraicFPP.UnitaryCommutingDeterminant

/-! The determinant intertwines the two scalar types of a balanced block. -/
noncomputable section
open Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 510000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace UnitaryDeterminant
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Commutation relations of the off-diagonal matrix units $B$ with
the matrix units $P,Q$ of the two compact factors. -/
structure Relations (B P Q : Fin n → Fin n → Module.End ℂ V) : Prop where
  commute : ∀ i j k l, ⁅B i j,B k l⁆ = 0
  right : ∀ i j k l, ⁅P i j,B k l⁆ = if l = i then -B k j else 0
  left : ∀ i j k l, ⁅Q i j,B k l⁆ = if k = j then B i l else 0

theorem Scalar.transpose {T : Fin n → Fin n → Module.End ℂ V} {c : ℂ} {v : V}
    (hv : Scalar T c v) : Scalar (fun i j ↦ T j i) c v := by
  intro i j
  rw [hv j i]
  by_cases h : j = i
  · subst j; rfl
  rw [if_neg h,if_neg (Ne.symm h)]

/-- Lower the first determinant character and raise the second one.
The value on the resulting vector is the product of the assigned
split parameters times the value on the starting vector. -/
theorem Relations.transfer {B P Q : Fin n → Fin n → Module.End ℂ V}
    (h : Relations B P Q) {a b : ℂ} {v : V}
    (hp : Scalar P a v) (hq : Scalar Q b v)
    (f : V →ₗ[ℂ] ℂ) (x : Fin n → ℂ)
    (hf : ∀ i j, i ≤ j → ∀ w, f ((B i j + P i j) w) =
      if i = j then (x i + ((n - (i.val + 1) : ℕ) : ℂ) + a) * f w else 0) :
    ∃ D ∈ Algebra.adjoin ℂ (Set.range (Function.uncurry B)),
      f (D v) = (∏ i, x i) * f v ∧ Scalar P (a-1) (D v) ∧ Scalar Q (b+1) (D v) ∧
        ∀ T : Module.End ℂ V, (∀ i j, ⁅T,B i j⁆ = 0) → ⁅T,D⁆ = 0 := by
  obtain ⟨R,_,_,ι,M,he,hm⟩ := commuting_coordinates B h.commute
  have hc : Columns ι M (fun i j ↦ -P i j) := by
    intro i j k l
    rw [he,he,neg_lie,h.right]
    split <;> simp
  have hr : Columns ι Mᵀ (fun i j ↦ Q j i) := by
    intro i j k l
    simp only [transpose_apply,he,h.left]
  refine ⟨ι M.det,hm,evaluate hc hp.neg ?_,?_,?_,?_⟩
  · intro i j hij w
    have e := hf i j hij w
    rw [LinearMap.add_apply,map_add] at e
    rw [he,LinearMap.neg_apply,map_neg,sub_neg_eq_add,← e,add_comm (f (B i j w)),neg_add_cancel_left]
  · have h' := (hc.shift hp.neg).neg
    simpa only [neg_add_rev,neg_neg,sub_eq_add_neg,add_comm] using h'
  · have h' := (hr.shift hq.transpose).transpose
    rw [det_transpose] at h'
    exact h'
  intro T ht
  exact det_commutes ι M T fun i j ↦ by rw [he]; exact ht i j

end UnitaryDeterminant

end ClassicalFPP
