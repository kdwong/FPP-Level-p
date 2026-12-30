import AlgebraicFPP.SpinCircleMultiplier

/-! Intertwining of the two lowest even circle modes. -/

noncomputable section
open Representation Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.CircleBlock
open Axes SectionThree

local notation "T" => ℂ × ℂ

def raising (z : ℂ) : Module.End ℂ T :=
  (LinearMap.inr ℂ ℂ ℂ).comp (((z + 1) / 2) • LinearMap.fst ℂ ℂ ℂ)

theorem raising_eq (z : ℂ) :
    raising z (1,0) = (0,circleRaisingOperator z (circleWeight 0) 0) := by
  refine Prod.ext rfl ?_
  change (z + 1) / 2 * 1 = circleRaisingOperator z (circleWeight 0) 0
  rw [circle_raising_weight]
  simp [circleWeight]

theorem raising_comp (s : ℝ) (hs : 0 < s) :
    (block s).comp (raising s) = (-raising (-s)).comp (block s) := by
  have hn : (s : ℂ) + 1 ≠ 0 := by exact_mod_cast (show s+1 ≠ 0 by linarith)
  apply LinearMap.ext
  intro x
  refine Prod.ext (neg_zero.symm) ?_
  change ratio s * (((s : ℂ) + 1) / 2 * x.1) = -((-(s : ℂ) + 1) / 2 * x.1)
  unfold ratio
  field_simp
  <;> ring

/-- Normalization and raising determine the weight-two multiplier. -/
def comparison : CircleRaising upper 0 where
  u := ((1,0) : T)
  w := ((1,0) : T)
  v := (1 : ℂ)
  nonzero := (one_ne_zero : (1 : ℂ) ≠ 0)
  B := raising
  C z := -raising z
  normalized s _ := Prod.ext rfl (mul_zero (ratio s))
  intertwines := raising_comp
  raise z := by
    change raising z (1,0) = (0,circleRaisingOperator z (circleWeight 0) 0 * 1)
    rw [mul_one, raising_eq]
  reflect z := by
    change -raising z (1,0) = -((0,circleRaisingOperator z (circleWeight 0) 0 * 1) : T)
    rw [mul_one, raising_eq]

end ClassicalFPP.SectionSeven.CircleBlock
