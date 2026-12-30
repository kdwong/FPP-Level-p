import ClassicalFPP.SectionEightMoving
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! Rank-one scalar identities on a full multiplicity space. -/
noncomputable section

namespace ClassicalFPP

/-- The normalized rank-one scalar with parameter x and wall c. -/
def transitionRatio (c x : ℝ) : ℝ := (c - x) / (c + x)

theorem transitionRatio_neg {c x : ℝ} (hc : 0 ≤ c) (hx : c < x) :
    transitionRatio c x < 0 :=
  div_neg_of_neg_of_pos (sub_neg.mpr hx) (by linarith)

namespace RankOneTransition
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {c x : ℝ}

/-- If R is the compact reflection, the normalized operator acts by 1
on its fixed space and by the transition ratio on its negative eigenspace. -/
def operator (R : Module.End ℝ V) (c x : ℝ) : Module.End ℝ V :=
  R + (c / (c+x)) • (LinearMap.id - R)

theorem fixed {R : Module.End ℝ V} {v : V} (hv : R v = v) :
    operator R c x v = v := by simp [operator, hv]

theorem negative {R : Module.End ℝ V} {v : V} (hv : R v = -v) (hd : c+x ≠ 0) :
    operator R c x v = transitionRatio c x • v := by
  have e : transitionRatio c x = -1 + c / (c+x) + c / (c+x) := by
    unfold transitionRatio
    field_simp
    ring
  simp only [operator, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.id_apply, hv, e]
  module

/-- The two projected transition equations determine the entire operator. -/
theorem eq_operator {R A : Module.End ℝ V} (hR : Function.Involutive R)
    (hfix : ∀ v, R v = v → A v = v)
    (hneg : ∀ v, R v = -v → (c+x) • A v = (c-x) • v) (hd : c+x ≠ 0) :
    A = operator R c x := by
  apply LinearMap.ext
  intro v
  have hp : R (v + R v) = v + R v := by rw [map_add, hR v, add_comm]
  have hm : R (v - R v) = -(v - R v) := by rw [map_sub, hR v, neg_sub]
  have h₁ : A (v + R v) = operator R c x (v + R v) := (hfix _ hp).trans (fixed hp).symm
  have h₂ : A (v - R v) = operator R c x (v - R v) := by
    rw [negative hm hd]
    apply smul_right_injective V hd
    dsimp only
    rw [hneg _ hm, smul_smul, transitionRatio, mul_div_cancel₀ _ hd]
  have he := congrArg₂ (· + ·) h₁ h₂
  rw [← map_add, ← map_add, add_add_sub_cancel, ← two_smul ℝ, map_smul, map_smul] at he
  exact smul_right_injective V (by norm_num : (2 : ℝ) ≠ 0) he

/-- Injectivity on the whole space, including all fixed spectator directions. -/
theorem injective {R : Module.End ℝ V} (hR : Function.Involutive R)
    (hc : 0 ≤ c) (hx : c < x) : Function.Injective (operator R c x) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have he : operator R c x (R v) = 0 := by
    simpa only [operator, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.id_apply, map_add, map_smul, map_sub, map_zero] using congrArg R hv
  have hp : v + R v = 0 := by
    rw [← fixed (c := c) (x := x) (R := R)
      (show R (v + R v) = v + R v by rw [map_add, hR v, add_comm]), map_add, hv, he, add_zero]
  have hm : R v = -v := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hp)
  rw [negative hm (by linarith : c+x ≠ 0)] at hv
  exact (smul_eq_zero.mp hv).resolve_left (transitionRatio_neg hc hx).ne

end RankOneTransition

namespace SectionEight
variable {ι : Type*} {x : ι → ℝ} {S : Set ι} {δ t ε : ℝ}

/-- A moving end, a crossing with a fixed plane, or a sum-root crossing.
The parameters are the exponents after deformation by s. -/
inductive Crossing (x : ι → ℝ) (S : Set ι) (δ t ε s : ℝ) : ℝ → ℝ → Prop
  | last (i : ι) (hi : i ∈ S) : Crossing x S δ t ε s (1/2 + δ + ε*t) (x i + s)
  | difference (i j : ι) (hi : i ∈ S) (hj : j ∉ S) :
      Crossing x S δ t ε s 2 (x i + s - x j)
  | sum (i j : ι) (hi : i ∈ S) (hne : i ≠ j) (u : ℝ) (hu : 0 ≤ u) :
      Crossing x S δ t ε s 2 (x i + s + (x j + u))

theorem Crossing.bounds {s c y : ℝ} (h : Crossing x S δ t ε s c y)
    (hm : Moving x δ t S) (hδ : 0 ≤ δ) (ht : |t| ≤ 1/2)
    (hε : ε = 1 ∨ ε = -1) (hdir : ε*t ≤ 0) (hs : 0 ≤ s) : 0 ≤ c ∧ c < y := by
  cases h with
  | last i hi =>
    have he : ε*t = -|t| := by
      rcases hε with rfl | rfl
      · rw [abs_of_nonpos (by linarith : t ≤ 0)]; ring
      · rw [abs_of_nonneg (by linarith : 0 ≤ t)]; ring
    constructor <;> linarith [hm.last i hi]
  | difference i j hi hj => constructor <;> linarith [hm.difference i j hi hj]
  | sum i j hi hne u hu => constructor <;> linarith [hm.sum i j hi hne]

end SectionEight
end ClassicalFPP
