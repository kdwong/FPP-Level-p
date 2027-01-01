import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagEndKernel
import ClassicalFPP.SectionSixRankOne

/-! Application of the spherical calculation to the restriction in stages. -/
noncomputable section
open Module Representation
open scoped Classical TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 580000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSix.IntegralDatum

variable {R : IntegralDatum} {K U : Type} [Group K] [AddCommGroup U] [Module ℂ U]
  {α : Representation ℂ K R.LargeSpace} {ρ : Representation ℂ K R.SmallSpace}
  {τ : Representation ℂ K U}


open Sphere EndRestriction
variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

structure SphericalEnd (α : Representation ℂ K R.LargeSpace)
    (ρ : Representation ℂ K R.SmallSpace) (σ : Representation ℂ K X)
    (T : X →ₗ[ℂ] Y) (u : ℝ) where
  G : Type
  [group : Group G]
  r : G →* K
  q : G → Option (Fin R.d) → ℂ
  axes : Coordinates (R := R) α ρ r q
  V : Type
  [add : AddCommGroup V]
  [space : Module ℂ V]
  π : Representation ℂ G V
  v : V
  ε : Dual ℂ V
  source : X →ₗ[ℂ] V
  target : Y →ₗ[ℂ] V
  integral : Module.End ℂ V
  stages : integral.comp source = target.comp T
  equivariant : ∀ g x, source (σ (r g) x) = π g (source x)
  stabilizer : Symmetries axes (ε.comp source) σ
  constant : ∀ k, π k v = v
  unit : ε v = 1
  separates : ∀ w, (∀ k, ε (π k w) = 0) → w = 0
  plus : Sphere.Action (u : ℂ) π v ε q
  minus : Sphere.Action (-(u : ℂ)) π v ε q
  lowest : integral v = v
  compact : ∀ k, integral.comp (π k) = (π k).comp integral
  split : integral.comp (plus.Γ (H R.d)) = (minus.Γ (H R.d)).comp integral

attribute [instance] SphericalEnd.group SphericalEnd.add SphericalEnd.space
namespace SphericalEnd

variable {σ : Representation ℂ K X} {u : ℝ} {T : X →ₗ[ℂ] Y}
  (B : SphericalEnd (R := R) α ρ σ T u)

theorem kernel (hu : (R.d : ℝ)/2 < u) (h : InColumns (R := R) α ρ τ)
    (j : τ.IntertwiningMap σ) (x : U) (hz : T (j x) = 0) : B.source (j x) = 0 := by
  apply end_kernel B.plus B.constant B.unit B.separates B.minus B.integral B.lowest
    B.compact B.split hu
  · have ht : Symmetries B.axes ((B.ε.comp B.source).comp j.toLinearMap) τ := by
      intro i
      rcases B.stabilizer i with hp|⟨s,hs,ha,hb⟩
      · exact .inl hp
      refine .inr ⟨s,?_,ha,hb⟩
      intro v
      change B.ε (B.source (j (τ (B.r s) v))) = B.ε (B.source (j v))
      rw [j.isIntertwining]
      exact hs _
    have ht' := coefficient B.axes _ ht h x
    simpa only [LinearMap.comp_apply,Representation.IntertwiningMap.coe_toLinearMap,
      j.isIntertwining,B.equivariant] using ht'
  · exact (LinearMap.congr_fun B.stages (j x)).trans ((congrArg B.target hz).trans (map_zero _))

#print axioms kernel
end SphericalEnd
end ClassicalFPP.SectionSix.IntegralDatum
