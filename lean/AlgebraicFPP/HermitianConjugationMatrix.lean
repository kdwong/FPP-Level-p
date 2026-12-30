import SharedGK.Modules.Basic

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxRecDepth 2500
set_option maxHeartbeats 560000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Complexification

variable {g I : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [Fintype I] [DecidableEq I]

/-- The conjugation for the special unitary Lie algebra. -/
def hermitianConj (D : Matrix I I ℂ) :
    Matrix I I ℂ →ₗ⋆[ℂ] Matrix I I ℂ where
  toFun Y := -(D * Yᴴ * D)
  map_add' := by
    intro Y Z
    rw [conjTranspose_add,Matrix.mul_add,Matrix.add_mul,neg_add]
  map_smul' := by
    intro a Y
    rw [conjTranspose_smul,Matrix.mul_smul,Matrix.smul_mul,smul_neg,starRingEnd_apply]

theorem hermitianConj_involutive (D : Matrix I I ℂ) (ha : Dᴴ = D)
    (hd : D * D = 1) : Function.Involutive (hermitianConj D) := by
  intro X
  change -(D * (-(D * Xᴴ * D))ᴴ * D) = X
  rw [conjTranspose_neg,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      ha,Matrix.mul_neg,Matrix.neg_mul,neg_neg,← Matrix.mul_assoc D D,hd,one_mul,
      Matrix.mul_assoc,hd,mul_one]

theorem hermitianConj_trace (D : Matrix I I ℂ) (hd : D * D = 1)
    (X : Matrix I I ℂ) : (hermitianConj D X).trace = -star X.trace := by
  change (-(D * Xᴴ * D)).trace = _
  rw [trace_neg,trace_mul_cycle,hd,one_mul,trace_conjTranspose]

end Complexification
end ClassicalFPP.ABPTV
