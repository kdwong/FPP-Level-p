import ClassicalFPP.RationalTrace
import ClassicalFPP.EnvelopingCoaction
import Mathlib.Algebra.Lie.TraceForm

/-! Rational invariance of the Killing pairing against a fixed adjoint vector. -/

noncomputable section

open LieAlgebra TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace ClassicalFPP.RationalComodule

attribute [local instance] LieRing.ofAssociativeRing

variable {B g : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]

private def fixedAdjointComposite (Y : g) : g →ₗ[ℂ] Module.End ℂ g where
  toFun x := (LieAlgebra.ad ℂ g x).comp (LieAlgebra.ad ℂ g Y)
  map_add' x z := by
    ext v
    simp only [map_add, LinearMap.add_apply, LinearMap.comp_apply]
  map_smul' t x := by
    ext v
    simp only [map_smul, LinearMap.smul_apply, LinearMap.comp_apply,
      RingHom.id_apply]

variable (c : TauCeti.Comodule ℂ B g)
  (hbr : EnvelopingCoaction.PreservesBracket c)

include hbr in

/-- If the adjoint coaction fixes (Y), the Killing functional
(x\mapsto\kappa(x,Y)) is rationally invariant. -/
theorem killingForm_fixed_rational (Y : g)
    (hY : c.coact Y = Y ⊗ₜ[ℂ] (1 : B)) (x : g) :
    ((killingForm ℂ g).flip Y).rTensor B (c.coact x) =
      killingForm ℂ g x Y ⊗ₜ[ℂ] (1 : B) := by
  letI := c
  let adY : Module.End ℂ g := LieAlgebra.ad ℂ g Y
  let r := fixedAdjointComposite Y
  have hYaction (v : g) :
      c.coact (adY v) = adY.rTensor B (c.coact v) := by
    have h := hbr Y v
    rw [hY] at h
    change c.coact (adY v) = _ at h ⊢
    rw [h]
    induction c.coact v using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb =>
      simp only [TensorProduct.tmul_add, map_add, ha, hb]
    | tmul w b =>
      simp only [tensorCombine_tmul_tmul, LinearMap.rTensor_tmul,
        TensorProduct.lift.tmul, one_mul]
      rfl
  have hcombine (a b : g ⊗[ℂ] B) :
      (TensorProduct.lift (LieAlgebra.ad ℂ g).toLinearMap).rTensor B
        (tensorCombine (a ⊗ₜ[ℂ] adY.rTensor B b)) =
      (TensorProduct.lift r).rTensor B (tensorCombine (a ⊗ₜ[ℂ] b)) := by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add a a' ha ha' =>
      simp only [TensorProduct.add_tmul, map_add, ha, ha']
    | tmul u z =>
      induction b using TensorProduct.induction_on with
      | zero => simp
      | add b b' hb hb' =>
        simp only [TensorProduct.tmul_add, map_add, hb, hb']
      | tmul v w =>
        simp only [LinearMap.rTensor_tmul, tensorCombine_tmul_tmul,
          TensorProduct.lift.tmul]
        rfl
  have hr (u v : g) :
      c.coact (r u v) =
        (TensorProduct.lift r).rTensor B
          (tensorCombine (c.coact u ⊗ₜ[ℂ] c.coact v)) := by
    change c.coact ⁅u, adY v⁆ = _
    rw [hbr u (adY v), hYaction, hcombine]
  have ht := trace_rational r hr x
  have he (u : g) : LinearMap.trace ℂ g (r u) = killingForm ℂ g u Y := by
    exact (killingForm_apply_apply ℂ g u Y).symm
  change (((LinearMap.trace ℂ g).comp r).rTensor B) (c.coact x) =
    killingForm ℂ g x Y ⊗ₜ[ℂ] (1 : B)
  rw [← he x]
  exact ht

end ClassicalFPP.RationalComodule
