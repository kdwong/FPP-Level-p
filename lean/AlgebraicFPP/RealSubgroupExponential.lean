import AlgebraicFPP.RealTangentPowers
import ClassicalFPP.ComplexPointFamily

/-! Exponentiation of a real compact tangent vector on complex regular functions. -/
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

open DerivationSeries
open scoped RingTheory.LinearMap
variable (Z : AlgebraicGroupLieAlgebra ℝ A)

def exponentialPoint (t : ℝ) : WithConv (A →ₐ[ℝ] ℝ) :=
  toConv (curve Z.val (Bialgebra.counitAlgHom ℝ A) (invariant_locally_finite Z) t)

theorem exponentialPoint_zero : exponentialPoint Z 0 = 1 := by
  apply WithConv.ext
  exact AlgHom.ext fun a ↦
    (exponential Z.val (Bialgebra.counitAlgHom ℝ A) (invariant_locally_finite Z) a).2.1

variable {Z} {D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)} (h : RealLift D Z)

include h in
theorem RealLift.derivative (a : ℂ ⊗[ℝ] A) :
    HasDerivAt (fun t ↦ complexPoint A (exponentialPoint Z t).ofConv a)
      (tangentFunctional (B) D a) 0 := by
  induction a using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using hasDerivAt_const (0 : ℝ) (0 : ℂ)
  | add x y hx hy =>
    simp only [map_add]
    exact hx.add hy
  | tmul z a =>
    have he : tangentFunctional (B) D (z ⊗ₜ[ℝ] a) =
        z * (Coalgebra.counit (R := ℝ) (Z.val a) : ℂ) := by
      rw [← h a,← smul_eq_mul,← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [he]
    have hd := (exponential Z.val (Bialgebra.counitAlgHom ℝ A)
      (invariant_locally_finite Z) a).2.2
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hd).const_mul z

include h in
/-- Expansion on a regular function, with the coefficients calculated
in the convolution algebra of the complexified coordinate ring. -/
theorem RealLift.expansion (t : ℝ) (a : ℂ ⊗[ℝ] A) :
    HasSum (fun n : ℕ ↦ ((t ^ n / n.factorial : ℝ) : ℂ) *
      (toConv (tangentFunctional (B) D) ^ n).ofConv a)
      (complexPoint A (exponentialPoint Z t).ofConv a) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simpa only [map_add,mul_add] using hx.add hy
  | tmul z a =>
    have hr := ((exponential Z.val (Bialgebra.counitAlgHom ℝ A)
      (invariant_locally_finite Z) a).1 t).hasSum
    have ht := (hr.map Complex.ofRealCLM Complex.ofRealCLM.continuous).mul_left z
    rw [complexPoint_tmul]
    refine ht.congr_fun ?_
    intro n
    have he : (toConv (tangentFunctional (B) D) ^ n).ofConv (z ⊗ₜ[ℝ] a) =
        z * (Coalgebra.counit (R := ℝ) ((Z.val.toLinearMap ^ n) a) : ℂ) := by
      rw [← h.power n a,← smul_eq_mul,← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    simp only [he,Function.comp_apply,Complex.ofRealCLM_apply,term,Complex.ofReal_mul,
      Bialgebra.counitAlgHom_apply]
    ring

end ClassicalFPP.CompactFactor
