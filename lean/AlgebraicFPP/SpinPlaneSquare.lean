import AlgebraicFPP.SpinCliffordGenerator
import AlgebraicFPP.SpinProductDerivative
import ClassicalFPP.SpinPlaneWeights

/-! The square of a Cartan rotation on the two spin rows and its
contragredient. -/

noncomputable section
open Module Representation CliffordAlgebra Langlands.RealCoveringGroups
  Langlands.ClassicalAndExceptionalGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.Axes
open SpinClifford
variable {n c : ℕ}

open LieAlgebra Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  (F : CliffordAlgebra (form (Fin n)) →ₐ[ℂ] End ℂ V)
open RealFrame
variable {W : Type} [AddCommGroup W] [Module ℂ W]
  (G : CliffordAlgebra (form (Fin c)) →ₐ[ℂ] End ℂ W)
  (ε δ : ℂ)

abbrev spinTensorSpace := (spinRow F ε) ⊗[ℂ] (spinRow G δ)

abbrev spinPairGenerator :=
  pairGenerator (firstGenerator (rowGenerator F ε))
    (secondGenerator (rowGenerator G δ))

def dualCartanPlane (p : SpinPlanes n c) : End ℂ (Dual ℂ (spinTensorSpace F G ε δ)) :=
  -((Complex.I • spinPairGenerator F G ε δ p).dualMap)

theorem rowGenerator_square {i j : Fin n} (h : i ≠ j) :
    rowGenerator F ε i j * rowGenerator F ε i j = -(1/4 : ℂ) • (1 : End ℂ (spinRow F ε)) := by
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  exact LinearMap.congr_fun (rotation_square F h) x.val

theorem spinPairGenerator_square (p : SpinPlanes n c) (x : spinTensorSpace F G ε δ) :
    spinPairGenerator F G ε δ p (spinPairGenerator F G ε δ p x) = -(1/4 : ℂ) • x := by
  cases p with
  | inl p =>
    simp only [spinPairGenerator,pairGenerator,firstGenerator,secondGenerator,
      LinearMap.lTensor_zero,add_zero]
    rw [← End.mul_apply,← LinearMap.rTensor_mul,rowGenerator_square F ε p.property,
      LinearMap.rTensor_smul,LinearMap.smul_apply]
    exact congrArg (fun v ↦ -(1/4 : ℂ) • v) (LinearMap.rTensor_id_apply _ _ x)
  | inr p =>
    simp only [spinPairGenerator,pairGenerator,firstGenerator,secondGenerator,
      LinearMap.rTensor_zero,zero_add]
    rw [← End.mul_apply,← LinearMap.lTensor_mul,rowGenerator_square G δ p.property,
      LinearMap.lTensor_smul,LinearMap.smul_apply]
    exact congrArg (fun v ↦ -(1/4 : ℂ) • v) (LinearMap.lTensor_id_apply _ _ x)

theorem dualCartanPlane_apply (p : SpinPlanes n c) (l : Dual ℂ (spinTensorSpace F G ε δ))
    (x : spinTensorSpace F G ε δ) :
    dualCartanPlane F G ε δ p l x = -(Complex.I * l (spinPairGenerator F G ε δ p x)) := by
  change -(l (Complex.I • spinPairGenerator F G ε δ p x)) = _
  rw [map_smul,smul_eq_mul]

theorem dualCartanPlane_square (p : SpinPlanes n c) (l : Dual ℂ (spinTensorSpace F G ε δ)) :
    dualCartanPlane F G ε δ p (dualCartanPlane F G ε δ p l) = (1/4 : ℂ) • l := by
  apply LinearMap.ext
  intro x
  rw [dualCartanPlane_apply,dualCartanPlane_apply,spinPairGenerator_square,map_smul,
    LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,mul_neg,neg_neg,← mul_assoc,Complex.I_mul_I]
  ring

theorem spinAxis_commute {i j k : Fin n} (hi : k ≠ i) (hj : k ≠ j) (x : spinRow F ε) :
    spinAxisEquiv F ε k (rowGenerator F ε i j x) =
      rowGenerator F (-ε) i j (spinAxisEquiv F ε k x) := by
  have h := rotation_on_coordinate F i j k
  rw [if_neg (Ne.symm hj),if_neg (Ne.symm hi),sub_self,Ring.lie_def,sub_eq_zero] at h
  exact Subtype.ext (LinearMap.congr_fun h.symm x.val)

theorem spinAxis_anticommute {i j : Fin n} (h : i ≠ j) (x : spinRow F ε) :
    spinAxisEquiv F ε i (rowGenerator F ε i j x) =
      -(rowGenerator F (-ε) i j (spinAxisEquiv F ε i x)) := by
  have he : coordinate F i * rotation F i j = -(rotation F i j * coordinate F i) := by
    rw [SpinClifford.rotation,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,mul_assoc (coordinate F i)
      (coordinate F j),coordinate_anticommute F (Ne.symm h),mul_neg,smul_neg,neg_neg]
  exact Subtype.ext (LinearMap.congr_fun he x.val)

end ClassicalFPP.SectionSeven.Axes
