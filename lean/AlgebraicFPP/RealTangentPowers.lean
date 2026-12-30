import AlgebraicFPP.RealTangentCurve
import ClassicalFPP.CompactHeckeAction

/-! Convolution powers of an infinitesimal character of a real Hopf algebra. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "B" => ℂ ⊗[ℝ] A
local notation "G" => WithConv (A →ₐ[ℝ] ℝ)

open TauCeti.Comodule
open scoped RingTheory.LinearMap

/-- The real tangent vector induces the specified tangent functional on
the complexification. -/
def RealLift (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
    (Z : AlgebraicGroupLieAlgebra ℝ A) : Prop :=
  ∀ a, tangentFunctional (ℂ ⊗[ℝ] A) D (1 ⊗ₜ[ℝ] a) =
    (Coalgebra.counit (R := ℝ) (Z.val a) : ℂ)

local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "ε" => (Coalgebra.counit : A →ₗ[ℝ] ℝ)
variable {D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)}
  {Z : AlgebraicGroupLieAlgebra ℝ A} (h : RealLift D Z)

include h in
theorem RealLift.convolve (f : (ℂ ⊗[ℝ] A) →ₗ[ℂ] ℂ) (g : A →ₗ[ℝ] ℝ)
    (hf : ∀ a, f (1 ⊗ₜ[ℝ] a) = (g a : ℂ)) (a : A) :
    (toConv f * toConv (tangentFunctional (B) D)).ofConv (1 ⊗ₜ[ℝ] a) =
      (g (Z.val a) : ℂ) := by
  let d : A →ₗ[ℝ] ℝ := (ε).comp Z.val.toLinearMap
  have he : Z.val a = LinearMap.tensorComponent d (Coalgebra.comul (R := ℝ) a) :=
    (congrArg (fun F : Derivation ℝ A A ↦ F a)
      (extend_evaluateDerivationAtIdentity ℝ A Z.val Z.property)).symm
  rw [he,LinearMap.convMul_def,ofConv_toConv,LinearMap.comp_apply,LinearMap.comp_apply,
    TensorProduct.comul_tmul]
  change (LinearMap.mul' ℂ ℂ) (TensorProduct.map f (tangentFunctional (B) D)
    (TensorProduct.AlgebraTensorModule.tensorTensorTensorComm ℝ ℂ ℝ ℂ ℂ ℂ A A
      (((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) ⊗ₜ[ℝ] Coalgebra.comul (R := ℝ) a))) = _
  generalize Coalgebra.comul (R := ℝ) a = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [TensorProduct.tmul_add,map_add,Complex.ofReal_add,hx,hy]
  | tmul b c =>
    rw [TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
      TensorProduct.map_tmul,LinearMap.mul'_apply,hf,h c,LinearMap.tensorComponent_tmul,
      map_smul,smul_eq_mul,Complex.ofReal_mul,mul_comm]
    <;> rfl

include h in
theorem RealLift.power (n : ℕ) (a : A) :
    (toConv (tangentFunctional (B) D) ^ n).ofConv (1 ⊗ₜ[ℝ] a) =
      ((ε) ((Z.val.toLinearMap ^ n) a) : ℂ) := by
  induction n generalizing a with
  | zero =>
    rw [pow_zero,pow_zero]
    change Coalgebra.counit (R := ℂ) (1 ⊗ₜ[ℝ] a : B) = _
    simp [TensorProduct.counit_tmul,Algebra.smul_def]
  | succ n ih =>
    rw [pow_succ,pow_succ Z.val.toLinearMap]
    exact h.convolve _ ((ε).comp (Z.val.toLinearMap ^ n)) ih a

end ClassicalFPP.CompactFactor
