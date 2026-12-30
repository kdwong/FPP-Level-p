import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Lie.OfAssociative

/-! Duality with respect to the trace form of a Lie representation. -/
noncomputable section
open Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing

variable {g ι J : Type} [LieRing g] [LieAlgebra ℂ g] [Fintype J] [DecidableEq J]
local notation "Mat" => Matrix J J ℂ

/-- The trace form of $L$. -/
def tracePair (L : g →ₗ⁅ℂ⁆ Mat) : g →ₗ[ℂ] g →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun X Y ↦ (L X * L Y).trace)
    (by intros; rw [map_add,Matrix.add_mul,trace_add])
    (by intros; rw [map_smul,Matrix.smul_mul,trace_smul])
    (by intros; rw [map_add,Matrix.mul_add,trace_add])
    (by intros; rw [map_smul,Matrix.mul_smul,trace_smul])

theorem tracePair_symm (L : g →ₗ⁅ℂ⁆ Mat) (X Y : g) : tracePair L X Y = tracePair L Y X :=
  trace_mul_comm _ _

theorem tracePair_bracket (L : g →ₗ⁅ℂ⁆ Mat) (Z X Y : g) :
    tracePair L ⁅Z,X⁆ Y = - tracePair L ⁅Z,Y⁆ X := by
  rw [tracePair_symm L ⁅Z,Y⁆,eq_neg_iff_add_eq_zero]
  change (L ⁅Z,X⁆ * L Y).trace + (L X * L ⁅Z,Y⁆).trace = 0
  rw [LieHom.map_lie,LieHom.map_lie,Ring.lie_def,Ring.lie_def,Matrix.sub_mul,Matrix.mul_sub,
    trace_sub,trace_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_cycle (L X) (L Y)]
  abel

/-- Two finite families $b_i,d_i$ whose contraction is the identity for
the trace form. Linear independence is unnecessary. -/
structure DualTraceFamilies (L : g →ₗ⁅ℂ⁆ Mat) (ι : Type) [Fintype ι] where
  b : ι → g
  d : ι → g
  recover : ∀ X : g, ∑ i, tracePair L X (b i) • d i = X

namespace DualTraceFamilies
variable [Fintype ι] {L : g →ₗ⁅ℂ⁆ Matrix J J ℂ} (D : DualTraceFamilies L ι)
  {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem recover_left (X : g) : ∑ i, tracePair L X (D.d i) • D.b i = X := by
  have h (Y : g) : tracePair L Y (∑ i, tracePair L X (D.d i) • D.b i) = tracePair L Y X := by
    rw [tracePair_symm L Y X]
    calc
      _ = tracePair L X (∑ i, tracePair L Y (D.b i) • D.d i) := by
        simp only [map_sum,map_smul,smul_eq_mul,mul_comm]
      _ = _ := by rw [D.recover]
  let T := ∑ i, tracePair L X (D.d i) • D.b i
  have he (i : ι) : tracePair L T (D.b i) = tracePair L X (D.b i) := by
    rw [tracePair_symm L T,tracePair_symm L X]
    exact h _
  exact (D.recover T).symm.trans ((Finset.sum_congr rfl (fun i _ ↦
    congrArg (fun z : ℂ ↦ z • D.d i) (he i))).trans (D.recover X))

/-- Infinitesimal invariance of the tensor $\sum_i b_i\otimes d_i$. -/
theorem invariant (f : g →ₗ[ℂ] g →ₗ[ℂ] V) (Z : g) :
    ∑ i, f ⁅Z,D.b i⁆ (D.d i) = - ∑ i, f (D.b i) ⁅Z,D.d i⁆ := by
  have hl (i : ι) : f ⁅Z,D.b i⁆ (D.d i) =
      ∑ j, tracePair L ⁅Z,D.b i⁆ (D.d j) • f (D.b j) (D.d i) := by
    conv_lhs => rw [← D.recover_left ⁅Z,D.b i⁆]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
  have hr (j : ι) : f (D.b j) ⁅Z,D.d j⁆ =
      ∑ i, tracePair L ⁅Z,D.d j⁆ (D.b i) • f (D.b j) (D.d i) := by
    conv_lhs => rw [← D.recover ⁅Z,D.d j⁆]
    simp only [map_sum,map_smul]
  simp only [hl,hr]
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tracePair_bracket,neg_smul]

end DualTraceFamilies
end ClassicalFPP
