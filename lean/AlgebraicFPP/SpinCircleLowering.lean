import SharedGK.Modules.Basic
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-! Passage from weight two to the weight-zero circle line. -/

noncomputable section
open LieAlgebra Module
set_option autoImplicit false
set_option maxHeartbeats 480000
namespace ClassicalFPP.SectionSeven.CircleBlock

attribute [local instance] LieRing.ofAssociativeRing

variable {g : Type} [LieRing g] [LieAlgebra ℂ g]

/-- The angular element has integral eigenvalues on the paired circle. -/
def rotation (e f : g) : g := Complex.I • (e - f)

/-- When $s=1$ or $s=-1$, this element sends weight $2s$ to weight zero. -/
def toZero (h e f : g) (s : ℂ) : g :=
  h + (s * Complex.I) • (e + f)

lemma toZero_left (h e f : g) (s : ℂ) :
    toZero h e f s = h + (2*s*Complex.I) • e - s • rotation e f := by
  unfold toZero rotation
  module

lemma toZero_right (h e f : g) (s : ℂ) :
    toZero h e f s = h + (2*s*Complex.I) • f + s • rotation e f := by
  unfold toZero rotation
  module

variable {h e f : g}

theorem lie_toZero (tr : IsSl2Triple h e f) {s : ℂ} (hs : s = 1 ∨ s = -1) :
    ⁅rotation e f,toZero h e f s⁆ = (-(2*s)) • toZero h e f s := by
  have hh : ⁅rotation e f,h⁆ = (-(2*Complex.I)) • (e+f) := by
    rw [rotation,smul_lie,sub_lie,← lie_skew e h,← lie_skew f h,
      tr.lie_h_e_nsmul,tr.lie_h_f_nsmul,two_smul,two_smul]
    module
  have ha : ⁅rotation e f,e+f⁆ = (2*Complex.I) • h := by
    rw [rotation,smul_lie,sub_lie,lie_add,lie_add,lie_self,lie_self,← lie_skew f e,tr.lie_e_f]
    module
  have hz : s * Complex.I * (2*Complex.I) = -(2*s) := by
    linear_combination 2*s * Complex.I_sq
  rw [toZero,lie_add,lie_smul,hh,ha,smul_smul,hz]
  rcases hs with rfl | rfl <;> module

theorem sends_to_zero {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : g →ₗ⁅ℂ⁆ End ℂ V) (tr : IsSl2Triple h e f)
    {s : ℂ} (hs : s = 1 ∨ s = -1) {v : V}
    (hv : π (rotation e f) v = (2*s) • v) :
    π (rotation e f) (π (toZero h e f s) v) = 0 := by
  have H := congrArg (fun X ↦ π X v) (lie_toZero tr hs)
  change π ⁅rotation e f,toZero h e f s⁆ v = _ at H
  rw [LieHom.map_lie,map_smul,LinearMap.smul_apply] at H
  change π (rotation e f) (π (toZero h e f s) v) - π (toZero h e f s) (π (rotation e f) v) =
    (-(2*s)) • π (toZero h e f s) v at H
  rw [hv,map_smul,neg_smul] at H
  exact sub_eq_iff_eq_add.mp H |>.trans (neg_add_cancel _)

end ClassicalFPP.SectionSeven.CircleBlock
