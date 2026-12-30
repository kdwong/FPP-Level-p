import SharedGK.Modules.Basic
import AlgebraicFPP.SphericalStabilizer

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

variable {V : Type} [LieRing V] [LieAlgebra ℂ V] [LieAlgebra ℝ V] [IsScalarTower ℝ ℂ V]

/-- Complex extension of a real Lie homomorphism with values in a
complex Lie algebra. -/
def extendReal (f : g →ₗ⁅ℝ⁆ V) : (ℂ ⊗[ℝ] g) →ₗ⁅ℂ⁆ V where
  toLinearMap := f.toLinearMap.liftBaseChange ℂ
  map_lie' {x y} := by
    let L := f.toLinearMap.liftBaseChange ℂ
    change L ⁅x,y⁆ = ⁅L x,L y⁆
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x z hx hz => simp only [map_add,add_lie,hx,hz]
    | tmul z X =>
      induction y using TensorProduct.induction_on with
      | zero => rw [← lie_skew,zero_lie,neg_zero,map_zero,lie_zero]
      | add y t hy ht =>
        rw [← lie_skew,add_lie,neg_add,lie_skew,lie_skew,map_add,hy,ht,map_add,lie_add]
      | tmul w Y =>
        dsimp only [L]
        rw [LieAlgebra.ExtendScalars.bracket_tmul,LinearMap.liftBaseChange_tmul,
          LinearMap.liftBaseChange_tmul,LinearMap.liftBaseChange_tmul,
          smul_lie,lie_smul,smul_smul]
        exact congrArg ((z*w) • ·) (f.map_lie X Y)

@[simp] theorem extendReal_tmul (f : g →ₗ⁅ℝ⁆ V) (z : ℂ) (x : g) :
    extendReal f (z ⊗ₜ[ℝ] x) = z • f x :=
  LinearMap.liftBaseChange_tmul _ _ _ _

variable (f : g →ₗ⁅ℝ⁆ V) (s : V →ₗ⋆[ℂ] V) (h : ∀ x, s (f x) = f x)
local notation "σ" => complexificationConjugation g

include h in
theorem extendReal_conj (X : ℂ ⊗[ℝ] g) :
    extendReal f (σ X) = s (extendReal f X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X Y hX hY => rw [map_add,map_add,hX,hY,map_add,map_add]
  | tmul z x => rw [complexificationConjugation_tmul,extendReal_tmul,
      extendReal_tmul,map_smulₛₗ,h]

include h in
/-- A faithful real representation fixed by a conjugation is faithful
after complexification. -/
theorem extendReal_injective (hf : Function.Injective f) :
    Function.Injective (extendReal f) := by
  intro X Y he
  have hz : extendReal f (X - Y) = 0 := by rw [map_sub,he,sub_self]
  rw [← sub_eq_zero,complexification_eq_parts (X - Y)]
  rw [complexification_eq_parts (X - Y),map_add,extendReal_tmul,extendReal_tmul,one_smul] at hz
  let u := complexificationPart Complex.reLm (X - Y)
  let v := complexificationPart Complex.imLm (X - Y)
  change f u + Complex.I • f v = 0 at hz
  have hw := congrArg s hz
  rw [map_add,map_smulₛₗ,h,h,map_zero,Complex.conj_I,neg_smul,← sub_eq_add_neg] at hw
  have hu : u = 0 := by
    apply hf
    rw [map_zero]
    have h₂ : (2 : ℂ) • f u = 0 := by
      rw [two_smul]
      exact (congrArg (f u + ·) (sub_eq_zero.mp hw)).trans hz
    exact (smul_eq_zero.mp h₂).resolve_left two_ne_zero
  have hv : v = 0 := by
    apply hf
    rw [hu,map_zero,zero_add] at hz
    rw [map_zero]
    exact (smul_eq_zero.mp hz).resolve_left Complex.I_ne_zero
  change (1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v = 0
  rw [hu,hv,TensorProduct.tmul_zero,TensorProduct.tmul_zero,zero_add]

end Complexification
end ClassicalFPP.ABPTV
