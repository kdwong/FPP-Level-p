import SharedGK.Modules.Basic
import ClassicalFPP.SectionSixNilradical
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalIsotropicRootSpaces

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

open SectionSix

/-- The defining antilinear involution for the quaternionic orthogonal
Lie algebra in paired coordinates. -/
def skewConj (c : I → Bool) : Matrix I I ℂ →ₗ⋆[ℂ] Matrix I I ℂ where
  toFun Y := -matrixTheta c Yᴴ
  map_add' := by
    intro X Y
    ext i j
    simp only [matrixTheta,conjTranspose_add,Matrix.neg_apply,Matrix.add_apply,mul_add,neg_add]
  map_smul' := by
    intro a X
    ext i j
    simp only [matrixTheta,conjTranspose_smul,Matrix.neg_apply,Matrix.smul_apply,
      smul_eq_mul,starRingEnd_apply]
    ring

theorem skewConj_involutive (c : I → Bool) : Function.Involutive (skewConj c) := by
  intro X
  change -matrixTheta c ((-matrixTheta c Xᴴ)ᴴ) = X
  ext i j
  cases hi : c i <;> cases hj : c j <;>
    simp [matrixTheta,rowSign,hi,hj]

theorem skewConj_stable (r : I → I) (hr : Function.Involutive r)
    (c : I → Bool) (hc : ∀ i, c (r i) = !(c i)) (X : Matrix I I ℂ)
    (hx : X ∈ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix r)) :
    skewConj c X ∈ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix r) := by
  rw [mem_orthogonalPairingLieAlgebra_iff r hr] at hx ⊢
  intro i j
  change (-matrixTheta c Xᴴ) (r j) (r i) = -((-matrixTheta c Xᴴ) i j)
  cases hi : c i <;> cases hj : c j <;>
    simp [matrixTheta,hc,hi,hj,rowSign,hx j i]

end Complexification
end ClassicalFPP.ABPTV
