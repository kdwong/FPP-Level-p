import AlgebraicFPP.PieriAdjointCoefficient
import AlgebraicFPP.HighestGradeRescaling

/-! The normalized dual on the highest line and the nonnegative diagonal coefficients. -/
noncomputable section
open Finset
open scoped ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace UnitaryPieri

variable {V W X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X]
variable {I : Type} [Fintype I] [DecidableEq I]
  (b : I → I → (W →ₗ[ℂ] V)) (g : PositiveForm V)
local notation "EndV" => Module.End ℂ V
local notation "EndW" => Module.End ℂ W
variable (q : PositiveForm W) (x : V)
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
local notation "c" => fun i j ↦ g.adjoint q (b i j)

theorem PositiveForm.highest_dual (hx : x ≠ 0) {T : EndV} {t : ℂ}
    (hT : IsAdjoint g T T) (ht : HighestGrade T t x)
    {φ : Module.Dual ℂ V} (hφ : HighestGrade.IsDual T t x φ) :
    g.form x = g.form x x • φ := by
  have he := hT x x
  rw [ht.1,map_smulₛₗ,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul] at he
  have hh := mul_right_cancel₀ (show g.form x x ≠ 0 from fun e ↦ hx (g.eq_zero e)) he
  apply hφ.proportional ht
  intro v
  rw [← hT x,ht.1,map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul,hh]

/-- The coefficient at the highest line is the squared norm of the
adjoint component divided by the squared norm of the highest vector. -/
def diagonalWeight (i j : I) : ℝ :=
  (q.form ((c) i j x) ((c) i j x)).re / (g.form x x).re

theorem diagonalWeight_nonnegative (i j : I) : 0 ≤ diagonalWeight b g q x i j :=
  div_nonneg (q.nonneg _) (g.nonneg _)

theorem diagonalWeight_pos (hx : x ≠ 0) (i j : I) (h : (c) i j x ≠ 0) :
    0 < diagonalWeight b g q x i j := div_pos (q.pos _ h) (g.pos _ hx)

theorem diagonalWeight_zero {i j : I} (h : (c) i j x = 0) :
    diagonalWeight b g q x i j = 0 := by
  change (q.form ((c) i j x) ((c) i j x)).re / _ = 0
  rw [h]
  simp

theorem coefficient_inner {φ : Module.Dual ℂ V} (hφ : g.form x = g.form x x • φ)
    (i j : I) (y : W) :
    g.form x x * φ (b i j y) = q.form ((c) i j x) y := by
  have he := LinearMap.congr_fun hφ (b i j y)
  rw [LinearMap.smul_apply,smul_eq_mul] at he
  rw [← he,← g.symm.eq (b i j y) x,g.adjoint_eq q,q.symm.eq]

theorem diagonalWeight_eq (hx : x ≠ 0) {φ : Module.Dual ℂ V}
    (hφ : g.form x = g.form x x • φ) (i j : I) :
    φ (b i j ((c) i j x)) = (diagonalWeight b g q x i j : ℂ) := by
  apply mul_left_cancel₀ (show g.form x x ≠ 0 from fun e ↦ hx (g.eq_zero e))
  rw [coefficient_inner b g q x hφ,diagonalWeight,Complex.ofReal_div]
  rw [← q.norm_real,← g.norm_real,mul_div_cancel₀ _ (fun e ↦ hx (g.eq_zero e))]

theorem adjoint_nonzero_of_highest (hx : x ≠ 0) {φ : Module.Dual ℂ V}
    (hφ : g.form x = g.form x x • φ) (i j : I) (y : W) (he : φ (b i j y) ≠ 0) :
    (c) i j x ≠ 0 := by
  intro h
  have hz := coefficient_inner b g q x hφ i j y
  rw [h,map_zero,LinearMap.zero_apply] at hz
  exact he ((mul_eq_zero.mp hz).resolve_left (fun e ↦ hx (g.eq_zero e)))

end UnitaryPieri

end ClassicalFPP
