import Mathlib.LinearAlgebra.Matrix.IsDiag
import AlgebraicFPP.Symplectic.FibreRestriction

/-! Weights on matrix units and the order of the positive roots. -/

noncomputable section
open Matrix LieAlgebra
open scoped Matrix Classical
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.PolarRestriction.Fibre
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I J : Type*} {w : I → ℝ} {u : J → ℝ}

namespace Realization
variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [Fintype I]
    (D : Realization L w)

def height (H : L) (i : I) := (D.matrix H i i).re

theorem nonzero_entry {x : L} (hx : x ≠ 0) : ∃ i j, D.matrix x i j ≠ 0 := by
  by_contra! h
  exact hx (D.inj (by rw [map_zero]; ext i j; exact h i j))

/-- Read the sign of a weight at any one nonzero entry. -/
theorem positive_iff {x H : L} {i j : I} {z : ℂ}
    (hx : D.matrix x i j ≠ 0) (hH : Matrix.IsDiag (D.matrix H)) (he : ⁅H,x⁆ = z • x) :
    0 < z.re ↔ D.height H j < D.height H i := by
  let v (k : I) := D.matrix H k k
  have hd : D.matrix H = Matrix.diagonal v := by
    ext k l
    by_cases h : k = l
    · subst l
      exact (Matrix.diagonal_apply_eq v k).symm
    · rw [hH h,Matrix.diagonal_apply_ne _ h]
  have hD := congrArg D.matrix he
  rw [D.matrix.map_lie,map_smul,hd] at hD
  have e : v i - v j = z := by
    apply mul_right_cancel₀ hx
    have h := congrFun (congrFun hD i) j
    simpa only [Ring.lie_def,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,
      Matrix.smul_apply,smul_eq_mul,sub_mul,mul_comm (D.matrix x i j)] using h
  change 0 < z.re ↔ (v j).re < (v i).re
  rw [← e, Complex.sub_re, sub_pos]

end Realization

namespace Selection
variable {L M : Type*} [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M]
  [Fintype I] [Fintype J] (a : Selection w u) (D : Realization L w) (E : Realization M u)

def Ordered (H : L) (K : M) : Prop :=
  ∀ i j, u i = u j → (E.height K i < E.height K j ↔ D.height H (a.axis i) < D.height H (a.axis j))

theorem extends_positive {H : L} {K : M} (ho : a.Ordered D E H K)
    (hd : Matrix.IsDiag (D.matrix H)) (he : Matrix.IsDiag (E.matrix K))
    (x : M) (z y : ℂ) (hx : a.product D E (x,0) ≠ 0)
    (hK : ⁅K,x⁆ = z • x)
    (hH : ⁅H,a.product D E (x,0)⁆ = y • a.product D E (x,0)) :
    0 < z.re → 0 < y.re := by
  have hn : x ≠ 0 := by
    rintro rfl
    exact hx (map_zero (a.product D E))
  obtain ⟨i,j,hij⟩ := E.nonzero_entry hn
  have hw : u j = u i := by
    by_contra h
    exact hij (E.support x i j (Ne.symm h))
  have hne : D.matrix (a.product D E (x,0)) (a.axis i) (a.axis j) ≠ 0 := by
    rw [a.product_matrix,a.extended_entry]
    exact hij
  exact fun hz ↦ (D.positive_iff hne hd hH).mpr
    ((ho j i hw).mp ((E.positive_iff hij he hK).mp hz))

theorem projects_positive {H : L} {K : M} (ho : a.Ordered D E H K)
    (hd : Matrix.IsDiag (D.matrix H)) (he : Matrix.IsDiag (E.matrix K))
    (x : L) (z y : ℂ) (hx : ((a.product D E).symm x).1 ≠ 0)
    (hH : ⁅H,x⁆ = z • x)
    (hK : ⁅K,((a.product D E).symm x).1⁆ = y • ((a.product D E).symm x).1) :
    0 < z.re → 0 < y.re := by
  obtain ⟨i,j,hij⟩ := E.nonzero_entry hx
  have hw : u j = u i := by
    by_contra h
    exact hij (E.support _ i j (Ne.symm h))
  have hne : D.matrix x (a.axis i) (a.axis j) ≠ 0 := by
    rw [a.product_first] at hij
    exact hij
  exact fun hz ↦ (E.positive_iff hij he hK).mpr
    ((ho j i hw).mpr ((D.positive_iff hne hd hH).mp hz))

end Selection
end ClassicalFPP.PolarRestriction.Fibre
