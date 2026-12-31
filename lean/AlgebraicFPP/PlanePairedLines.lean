import SharedGK.Modules.Basic
import AlgebraicFPP.SpinRealFrameAction
import ClassicalFPP.SignedMatrixGrading

/-! Split matrices on disjoint pairs of real coordinates. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes
attribute [local instance 100] LieRing.ofAssociativeRing

structure PairedLines (ι J : Type) where
  u : ι ↪ J
  v : ι ↪ J
  disjoint : ∀ i j, u i ≠ v j

namespace PairedLines
variable {ι J : Type} [Fintype J] [DecidableEq J] (R : PairedLines ι J)

def axis (i : ι) : Matrix J J ℂ := symmetricUnit (R.u i) (R.v i)

omit [Fintype J] in
theorem entry (i j : ι) :
    R.axis j (R.u i) (R.v i) = if i = j then 1 else 0 := by
  simp [axis,symmetricUnit,Matrix.single_apply,R.disjoint,eq_comm]

theorem square (i : ι) :
    R.axis i * R.axis i = single (R.u i) (R.u i) 1 + single (R.v i) (R.v i) 1 := by
  simp [axis,symmetricUnit,add_mul,mul_add,R.disjoint,Ne.symm (R.disjoint i i)]
  exact add_comm _ _

theorem cubic (i : ι) : R.axis i * R.axis i * R.axis i = R.axis i := by
  rw [R.square]
  simp [axis,symmetricUnit,add_mul,mul_add,R.disjoint,Ne.symm (R.disjoint i i)]

theorem distinct (i j : ι) (h : j ≠ i) : R.axis i * R.axis j = 0 := by
  simp [axis,symmetricUnit,add_mul,mul_add,matrix_unit_prod,R.disjoint,h]

end PairedLines
end ClassicalFPP.OrdinaryGrading
