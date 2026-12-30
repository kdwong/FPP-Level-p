import ClassicalFPP.InfinitesimalCharacter
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.RootSystem.Reduced
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A line joining the two opposite chambers with simple crossings. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct

namespace ClassicalFPP.OrdinaryInduction.Angular
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  (C : PositiveCartan g)

abbrev Pos := {a : C.h.root // 0 < (a.1 C.positiveElement).re}

def root (i : Pos C) : Dual ℂ C.h := C.rootSystem.root i.val

theorem root_pos (i : Pos C) : 0 < (root C i C.positiveElement).re := i.property

/-- The parameter at which the real part of a root vanishes along
the line T - tH, where H defines the initial positive system. -/
def crossing (i : Pos C) : Dual ℝ C.h :=
  ((root C i C.positiveElement).re)⁻¹ •
    (Complex.reLm.comp ((root C i).restrictScalars ℝ))

theorem crossing_apply (i : Pos C) (T : C.h) :
    crossing C i T = (root C i T).re / (root C i C.positiveElement).re := by
  rw [div_eq_inv_mul]
  rfl

private theorem real_part_determines_proportionality (a b : Dual ℂ C.h) (t : ℝ)
    (h : ∀ X, t * (b X).re = (a X).re) : (t : ℂ) • b = a := by
  apply LinearMap.ext
  intro X
  have hi := h (Complex.I • X)
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, Complex.I_mul_re,
    Complex.I_mul_re, mul_neg, neg_inj] at hi
  rw [LinearMap.smul_apply, smul_eq_mul]
  apply Complex.ext
  · simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      using h X
  · simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      using hi

/-- Distinct positive roots give distinct crossing forms by reducedness. -/
theorem crossing_injective : Function.Injective (crossing C) := by
  intro i j he
  by_contra hij
  have hneg : C.rootSystem.root i.val ≠ -C.rootSystem.root j.val := by
    intro h
    have hi := root_pos C i
    change root C i = -root C j at h
    rw [h, LinearMap.neg_apply, Complex.neg_re] at hi
    exact (not_lt.mpr (neg_nonpos.mpr (root_pos C j).le)) hi
  have hli := RootPairing.IsReduced.linearIndependent (P := C.rootSystem)
    (show i.val ≠ j.val from fun h ↦ hij (Subtype.ext h)) hneg
  let t := (root C i C.positiveElement).re / (root C j C.positiveElement).re
  apply (linearIndependent_fin2.mp hli).2 (t : ℂ)
  apply real_part_determines_proportionality C (root C i) (root C j) t
  intro X
  have hx := LinearMap.congr_fun he X
  rw [crossing_apply, crossing_apply] at hx
  have h₁ := (root_pos C i).ne'
  have h₂ := (root_pos C j).ne'
  unfold t
  rw [div_mul_eq_mul_div, div_eq_iff h₂]
  have hm := (div_eq_div_iff h₁ h₂).mp hx
  rw [mul_comm, ← hm]

theorem exists_simple_crossings : ∃ T : C.h, Function.Injective (fun i ↦ crossing C i T) := by
  let R := {p : Pos C × Pos C // p.1 ≠ p.2}
  let f (p : R) : Dual ℝ C.h := crossing C p.val.1 - crossing C p.val.2
  have hf (p : R) : ∃ X, f p X ≠ 0 := by
    have h : f p ≠ 0 := sub_ne_zero.mpr (fun h ↦ p.property (crossing_injective C h))
    exact DFunLike.ne_iff.mp h
  obtain ⟨T,hT⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists f hf
  refine ⟨T, ?_⟩
  intro i j h
  by_contra hn
  exact hT ⟨(i,j),hn⟩ (sub_eq_zero.mpr h)

def point (T : C.h) (t : ℝ) : C.h := T - (t : ℂ) • C.positiveElement

theorem root_point (i : Pos C) (T : C.h) (t : ℝ) :
    (root C i (point C T t)).re =
      (crossing C i T - t) * (root C i C.positiveElement).re := by
  rw [point, map_sub, map_smul, smul_eq_mul, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, crossing_apply,
    sub_mul, div_mul_cancel₀ _ (root_pos C i).ne']

theorem root_on_wall (i : Pos C) (T : C.h) :
    (root C i (point C T (crossing C i T))).re = 0 := by
  rw [root_point, sub_self, zero_mul]

theorem root_before_wall (i : Pos C) (T : C.h) (t : ℝ) :
    0 < (root C i (point C T t)).re ↔ t < crossing C i T := by
  rw [root_point, mul_pos_iff_of_pos_right (root_pos C i), sub_pos]

theorem root_after_wall (i : Pos C) (T : C.h) (t : ℝ) :
    0 < ((-root C i) (point C T t)).re ↔ crossing C i T < t := by
  rw [LinearMap.neg_apply, Complex.neg_re, root_point, ← neg_mul, neg_sub,
    mul_pos_iff_of_pos_right (root_pos C i), sub_pos]

end ClassicalFPP.OrdinaryInduction.Angular
