import AlgebraicFPP.SpinPlaneSpectrum
import Mathlib.LinearAlgebra.Contraction

/-! The negative transpose of a tensor action and its possible eigenvalues. -/

noncomputable section
open Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven.Axes

variable {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]

theorem EigenSpanning.dual_tensor {P Q R : ℂ → Prop} {T : End ℂ U} {S : End ℂ V}
    (h : EigenSpanning (-T.dualMap) P) (g : EigenSpanning (-S.dualMap) Q)
    {A : End ℂ (U ⊗[ℂ] V)}
    (ha : ∀ x y, A (x ⊗ₜ[ℂ] y) = T x ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] S y)
    (hp : ∀ z w, P z → Q w → R (z+w)) : EigenSpanning (-A.dualMap) R := by
  let e := TensorProduct.dualDistribEquiv ℂ U V
  let B := (-T.dualMap).rTensor (Dual ℂ V) + (-S.dualMap).lTensor (Dual ℂ U)
  have hb (l : Dual ℂ U) (m : Dual ℂ V) : B (l ⊗ₜ[ℂ] m) =
      (-T.dualMap) l ⊗ₜ[ℂ] m + l ⊗ₜ[ℂ] (-S.dualMap) m := rfl
  refine (h.tensor g hb hp).transport e ?_
  intro a
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a b h₁ h₂ => rw [map_add,map_add,map_add,h₁,h₂,map_add]
  | tmul l m =>
    apply TensorProduct.ext'
    intro x y
    change -(e (l ⊗ₜ[ℂ] m) (A (x ⊗ₜ[ℂ] y))) = _
    rw [ha,map_add,hb,map_add,LinearMap.add_apply]
    change -(l (T x) * m y + l x * m (S y)) =
      -(l (T x)) * m y + l x * -(m (S y))
    ring

theorem EigenSpanning.on_vector {T : End ℂ U} {P : ℂ → Prop}
    (h : EigenSpanning (-T.dualMap) P) {x : U} (hx : x ≠ 0)
    {z : ℂ} (he : T x = z • x) : P (-z) := by
  apply h.eigen (l := Module.Dual.eval ℂ U x)
  · intro h₀
    apply hx
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    exact fun l ↦ LinearMap.congr_fun h₀ l
  intro l
  change -(l (T x)) = -z * l x
  rw [he,map_smul,smul_eq_mul,neg_mul]

end ClassicalFPP.SectionSeven.Axes
