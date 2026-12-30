import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSignsParity

noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns

variable {n : ℕ}

def sign (b : Bool) : ℂ := if b then 1 else -1

theorem sign_square (b : Bool) : sign b * sign b = 1 := by
  cases b <;> simp [sign]

theorem sign_decide {z : ℂ} (h : z*z = 1) : sign (decide (z = 1)) = z := by
  have ht : (z-1)*(z+1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp ht with ht|ht
  · simp [sign, sub_eq_zero.mp ht]
  · have he : z = -1 := eq_neg_of_add_eq_zero_left ht
    rw [he]; norm_num [sign]

/-- The basis of the product, indexed by the orientation of each
plane and the distances from the respective lowest weights. -/
def tensorIndex (n : ℕ) : PlaneSigns n × (Fin n → ℕ) ≃ (Fin n → Bool × ℕ) where
  toFun p i := (decide (p.1.val i = 1),p.2 i)
  invFun u := (⟨fun i ↦ sign (u i).1,fun i ↦ sign_square _⟩,fun i ↦ (u i).2)
  left_inv := by
    rintro ⟨s,b⟩
    exact Prod.ext (Subtype.ext (funext fun i ↦ sign_decide (s.property i))) rfl
  right_inv := by
    intro u
    funext i
    change (decide (sign (u i).1 = 1),(u i).2) = u i
    rcases u i with ⟨s,b⟩
    cases s <;> norm_num [sign]

theorem sign_tensorIndex (s : PlaneSigns n) (a : Fin n → ℕ) (i : Fin n) :
    sign (tensorIndex n (s,a) i).1 = s.val i := sign_decide (s.property i)

theorem tensorIndex_update (s : PlaneSigns n) (a : Fin n → ℕ) (i : Fin n) (j : ℕ) :
    Function.update (tensorIndex n (s,a)) i ((tensorIndex n (s,a) i).1,j) =
      tensorIndex n (s,Function.update a i j) := by
  funext l
  by_cases h : l = i
  · subst l; simp [tensorIndex]
  · simp [tensorIndex,h]

end ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns
