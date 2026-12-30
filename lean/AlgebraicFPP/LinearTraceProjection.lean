import SharedGK.Modules.Basic
import AlgebraicFPP.LinearTraceKernel
import AlgebraicFPP.ScalarCircleSplitting

noncomputable section
open LieAlgebra LieModule Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing

variable {g I : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  [Fintype I] [DecidableEq I] {C : PositiveCartan g}

namespace MatrixRealization
variable (M : MatrixRealization g I)

variable [Nonempty I]

private def projectMatrix (X : Matrix I I ℂ) : g :=
  (M.contains_trace_kernel _ (trace_tracelessPart X)).choose

private theorem projectMatrix_spec (X : Matrix I I ℂ) :
    M.φ (M.projectMatrix X) = tracelessPart X :=
  (M.contains_trace_kernel _ (trace_tracelessPart X)).choose_spec

/-- Projection along the scalar matrices. -/
def traceProjection : Matrix I I ℂ →ₗ⁅ℂ⁆ g where
  toFun := M.projectMatrix
  map_add' X Y := M.injective (by simp only [M.projectMatrix_spec,map_add])
  map_smul' c X := M.injective (by simp only [M.projectMatrix_spec,map_smul,RingHom.id_apply])
  map_lie' {X Y} := M.injective (by simp only [M.projectMatrix_spec,LieHom.map_lie])

theorem phi_traceProjection (X : Matrix I I ℂ) :
    M.φ (M.traceProjection X) = X - traceCharacter X • 1 :=
  (M.contains_trace_kernel _ (trace_tracelessPart X)).choose_spec

/-- A central element of a Lie algebra with nondegenerate Killing form
vanishes. Hence the image has no scalar summand. -/
theorem traceProjection_phi (x : g) : M.traceProjection (M.φ x) = x := by
  have h : x - M.traceProjection (M.φ x) ∈ LieAlgebra.center ℂ g := by
    rw [LieModule.mem_maxTrivSubmodule]
    intro y
    apply M.injective
    rw [M.φ.map_lie,map_sub,M.phi_traceProjection,sub_sub_cancel,map_zero,
      Ring.lie_def,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,sub_self]
  rw [LieAlgebra.center_eq_bot,LieSubmodule.mem_bot,sub_eq_zero] at h
  exact h.symm

@[simp] theorem trace_phi (x : g) : (M.φ x).trace = 0 := by
  have h := trace_tracelessPart (M.φ x)
  change (M.φ x - traceCharacter (M.φ x) • (1 : Matrix I I ℂ)).trace = 0 at h
  rwa [← M.phi_traceProjection,M.traceProjection_phi] at h

@[simp] theorem traceCharacter_phi (x : g) : traceCharacter (M.φ x) = 0 := by
  change (M.φ x).trace / _ = 0
  rw [M.trace_phi,zero_div]

theorem trace_splitting :
    ABPTV.ScalarCircle.Splitting M.traceProjection traceCharacter 1 where
  onto x := ⟨M.φ x,M.traceProjection_phi x⟩
  separate X Y hp hd := by
    have he := congrArg M.φ hp
    rw [M.phi_traceProjection,M.phi_traceProjection,hd] at he
    rw [sub_eq_add_neg,sub_eq_add_neg] at he
    exact add_right_cancel he
  projected := M.injective (by rw [M.phi_traceProjection,traceCharacter_one,
    one_smul,sub_self,map_zero])
  normalized := traceCharacter_one

end MatrixRealization
end ClassicalFPP.SectionNine
