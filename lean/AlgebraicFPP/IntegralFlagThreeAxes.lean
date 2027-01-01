import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagPlaneKernel
import ClassicalFPP.SectionSixRankOne

/-! Restriction to a plane and a line, in either orientation. -/
noncomputable section
open Module Representation
open scoped Classical TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 930000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSix.IntegralDatum

variable {R : IntegralDatum} {K U : Type} [Group K] [AddCommGroup U] [Module ℂ U]
  {α : Representation ℂ K R.LargeSpace} {ρ : Representation ℂ K R.SmallSpace}
  {τ : Representation ℂ K U}

open SectionFour.RealPlane Langlands.RealCoveringGroups
open SignedDiscrete
variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {σ : Representation ℂ K X}

structure ThreeAxes (α : Representation ℂ K R.LargeSpace) (ρ : Representation ℂ K R.SmallSpace)
    (σ : Representation ℂ K X) (T : X →ₗ[ℂ] Y) (a : Fin R.r) (u : ℝ) where
  parity : ℕ
  x : ℂ
  t : ℂ
  difference : x - t = (u : ℂ) ∨ x - t = -(u : ℂ)
  r : planeCompactGroup →* K
  source : X →ₗ[ℂ] space parity (R.l a) (R.degrees a).1
  target : Y →ₗ[ℂ] space parity (R.l a) (R.degrees a).1
  integral : Module.End ℂ (space parity (R.l a) (R.degrees a).1)
  stages : integral.comp source = target.comp T
  norm : Normalized parity (R.l a) (R.degrees a).1 x t integral
  equivariant : ∀ g v, source (σ (r g) v) = compact parity (R.l a) (R.degrees a).1 g (source v)
  circle : CircleFrame (R := R) α ρ
  b : ℝ
  angle : circle.unit = (Real.cos b : ℂ) + Complex.I * Real.sin b
  rotation : circle.circle none = r (planeCircleRotation b)
  spectators : circle.OtherWeights (Y := space parity (R.l a) (R.degrees a).1) source σ (Finset.univ.erase a)

namespace ThreeAxes
variable {a : Fin R.r} {u : ℝ} {T : X →ₗ[ℂ] Y} (B : ThreeAxes (R := R) α ρ σ T a u)

private theorem regular {k : ℕ} {z : ℂ} (hu : ((k : ℝ) + 1)/2 < u)
    (hd : z = (u : ℂ) ∨ z = -(u : ℂ)) :
    z + ((k : ℂ) + 1) / 2 ≠ 0 ∧ z - ((k : ℂ) + 1) / 2 ≠ 0 := by
  have h : 0 ≤ (k : ℝ) := by positivity
  rcases hd with rfl|rfl <;> constructor <;> intro he <;>
    have := congrArg Complex.re he <;> simp at this <;> linarith

theorem kernel [Module.Finite ℂ U] (hu : ((R.l a : ℝ) + 1)/2 < u)
    (h : InColumns (R := R) α ρ τ)
    (j : τ.IntertwiningMap σ) (hz : ∀ v, T (j v) = 0) (v : U) : B.source (j v) = 0 := by
  let p : Representation.IntertwiningMap (τ.comp B.r) (compact B.parity (R.l a) (R.degrees a).1) :=
    ⟨B.source.comp j.toLinearMap,fun g ↦ LinearMap.ext fun w ↦ by
      change B.source (j (τ (B.r g) w)) = compact _ _ _ g (B.source (j w))
      rw [j.isIntertwining,B.equivariant]⟩
  obtain ⟨hd,hn⟩ := regular hu B.difference
  suffices hp : p = 0 from DFunLike.congr_fun hp v
  apply image_kernel (U := U) (τ := τ.comp B.r) B.integral B.norm hd hn p B.b
  · intro l y hy hne he
    refine degree_le (V := space B.parity (R.l a) (R.degrees a).1)
      (σ := compact B.parity (R.l a) (R.degrees a).1) B.circle a h
      (B.source.comp j.toLinearMap) ?_ B.b B.angle ?_ hy hne he
    · intro i hi
      obtain ⟨m,hm,hw⟩ := B.spectators i hi
      refine ⟨m,hm,fun w ↦ ?_⟩
      change B.source (j (τ _ w)) = _ • B.source (j w)
      rw [j.isIntertwining,hw]
    · intro w
      change B.source (j (τ _ w)) = compact _ _ _ _ (B.source (j w))
      rw [j.isIntertwining,B.rotation,B.equivariant]
  · intro w
    exact (LinearMap.congr_fun B.stages (j w)).trans ((congrArg B.target (hz w)).trans
      (map_zero B.target))

#print axioms kernel
end ThreeAxes
end ClassicalFPP.SectionSix.IntegralDatum
