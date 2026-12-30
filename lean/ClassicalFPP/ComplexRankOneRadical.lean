import ClassicalFPP.ComplexRankOne
import ClassicalFPP.SplitAdjointParabolic

/-! The positive restricted root vectors at the terminal wall. -/
noncomputable section
open LieAlgebra
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP

namespace ComplexRankOne
variable {g ι : Type} [LieRing g] [LieAlgebra ℂ g] (L : ComplexRankOne g ι)
local notation "E" => L.e
local notation "F" => L.f
local notation "H" => L.coroot
local notation "A" => L.axis
local notation "B" => L.form
local notation "P" i:arg => L.down i
local notation "Q" i:arg => L.up i

/-- Generators of the positive restricted root spaces. -/
def axialRoot := H + (F - E)
def upperRoot (i : ι) := Q i + L.fp i
def lowerRoot (i : ι) := P i - L.ep i

theorem axial_eigen : ⁅A,L.axialRoot⁆ = (2:ℂ) • L.axialRoot := by
  rw [axis,axialRoot,LieRing.lie_add,← lie_skew (E + F) H,LieRing.lie_add,L.coroot_e,
    L.coroot_f,lie_sub,add_lie,add_lie,lie_self,lie_self,zero_add,add_zero,
    ← lie_skew F E,coroot]
  module

theorem upper_eigen (i : ι) : ⁅A,L.upperRoot i⁆ = L.upperRoot i := by
  rw [axis,upperRoot,LieRing.lie_add,← lie_skew (E + F) (Q i),LieRing.lie_add,L.up_f,
    show ⁅Q i,E⁆ = 0 from L.vanish_e i,add_lie,L.commute_f,zero_add,add_zero,neg_neg,
    add_comm,up]

theorem lower_eigen (i : ι) : ⁅A,L.lowerRoot i⁆ = L.lowerRoot i := by
  rw [axis,lowerRoot,lie_sub,← lie_skew (E + F) (P i),LieRing.lie_add,L.down_e,
    show ⁅P i,F⁆ = 0 from L.vanish_f i,add_lie,L.commute_e,add_zero,zero_add,
    ← lie_skew F (L.ep i),down]
  abel

/-- Invariance pairs a positive adjoint eigenspace trivially with the
nonnegative parabolic. -/
theorem orthogonal {X Y S : g} {r : ℝ} (hr : 0 < r)
    (hx : ⁅S,X⁆ = (r:ℂ) • X) (hy : Y ∈ nonnegativeAdjointSubalgebra S) : B X Y = 0 := by
  suffices (nonnegativeAdjointSubalgebra S).toSubmodule ≤ LinearMap.ker (B X) from this hy
  refine iSup_le fun s Z hz ↦ ?_
  have he : ⁅S,Z⁆ = (s.val:ℂ) • Z := Module.End.mem_eigenspace_iff.mp hz
  have hf := L.invariant X S Z
  rw [he,← lie_skew X S,hx,map_smul,map_neg,map_smul,LinearMap.neg_apply,
    LinearMap.smul_apply,smul_eq_mul,smul_eq_mul] at hf
  have hn : (s.val:ℂ)+r ≠ 0 := by
    rw [← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (add_pos_of_nonneg_of_pos s.property hr).ne'
  change B X Z = 0
  apply (mul_eq_zero.mp (show ((s.val:ℂ)+r)*B X Z = 0 by
    rw [add_mul,hf,neg_add_cancel])).resolve_left hn

/-- The three families of linear forms measuring the compact correction. -/
def defect := B L.axialRoot
def downDefect (i : ι) := B (L.upperRoot i)
def upDefect (i : ι) := B (L.lowerRoot i)

end ComplexRankOne
end ClassicalFPP
