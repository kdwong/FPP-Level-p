import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalIsotropicRootSpaces
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Entries of skew-adjoint matrices for a paired basis. -/
noncomputable section
open Matrix Langlands.RealCoveringGroups
namespace ClassicalFPP
set_option autoImplicit false
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 410000

variable {J : Type} [Fintype J] [DecidableEq J]
  (o : J → J) (ho : Function.Involutive o)

theorem paired_trace_entry (i j : J)
    (X : skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o)) :
    ((orthogonalPairingRootVector o ho i j).val * X.val).trace = 2 * X.val j i := by
  change ((Matrix.single i j (1:ℂ) - Matrix.single (o j) (o i) 1) * X.val).trace = _
  rw [Matrix.sub_mul,trace_sub,trace_single_mul,trace_single_mul,one_smul,one_smul,
    (mem_orthogonalPairingLieAlgebra_iff o ho _).mp X.property j i,sub_neg_eq_add,two_mul]

end ClassicalFPP
