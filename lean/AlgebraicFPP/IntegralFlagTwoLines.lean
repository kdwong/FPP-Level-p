import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagLineSpan
import ClassicalFPP.SectionSixRankOne

/-! Restriction to the two-line principal series and exclusion of its kernel. -/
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

open SectionFour
open LineRestriction

local notation "V" => (ℤ →₀ ℂ)
local notation "v₀" => rankOneCompactWeightVector
variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]


variable {σ : Representation ℂ K X}

structure TwoLines (α : Representation ℂ K R.LargeSpace) (ρ : Representation ℂ K R.SmallSpace)
    (σ : Representation ℂ K X) (T : X →ₗ[ℂ] Y) (u : ℝ) where
  parity : ℤ
  fine : parity = 0 ∨ parity = 1
  source : X →ₗ[ℂ] (ℤ →₀ ℂ)
  target : Y →ₗ[ℂ] (ℤ →₀ ℂ)
  integral : Module.End ℂ (ℤ →₀ ℂ)
  stages : integral.comp source = target.comp T
  lowest : integral (v₀ 0) = v₀ 0
  raise : integral.comp (rankOneCompactRaise parity (u : ℂ)) =
    (rankOneCompactRaise parity (-(u : ℂ))).comp integral
  lower : integral.comp (rankOneCompactLower parity (u : ℂ)) =
    (rankOneCompactLower parity (-(u : ℂ))).comp integral
  rotations : ∀ r, ∃ F : CircleFrame (R := R) α ρ,
    F.OtherWeights ((coeff r).comp source) σ Finset.univ ∧
    ∀ v, source (σ (F.circle none) v) r = F.unit ^ |parity + 2*r| * source v r

namespace TwoLines

variable {u : ℝ} {T : X →ₗ[ℂ] Y} (B : TwoLines (R := R) α ρ σ T u)

theorem span_image (h : InColumns (R := R) α ρ τ) (j : τ.IntertwiningMap σ) (x : U) :
    B.source (j x) ∈ Submodule.span ℂ (v₀ '' indices B.parity) := by
  refine LineRestriction.span _ _ B.fine (fun r hr ↦ ?_)
  refine LineRestriction.bound (p := B.source.comp j.toLinearMap) h ?_ x hr
  obtain ⟨F,hF,he⟩ := B.rotations r
  refine ⟨F,?_,?_⟩
  · intro i hi
    obtain ⟨m,hm,hv⟩ := hF i hi
    refine ⟨m,hm,fun x ↦ ?_⟩
    change B.source (j (τ _ x)) r = _ • B.source (j x) r
    rw [j.isIntertwining]
    exact hv (j x)
  · intro z
    change B.source (j (τ _ z)) r = _ * B.source (j z) r
    rw [j.isIntertwining]
    exact he _

theorem injective (hu : 1 < u) :
    Set.InjOn B.integral (Submodule.span ℂ (v₀ '' indices B.parity)) := by
  have h₁ := B.raise
  have h₂ := B.lower
  rcases B.fine with h|h
  · rw [h] at h₁ h₂ ⊢
    exact rankOneCompact_even_injOn u (by exact_mod_cast (show u + 1 ≠ 0 by linarith))
      (by exact_mod_cast hu.ne') _ B.lowest h₁ h₂
  · rw [h] at h₂ ⊢
    exact rankOneCompact_odd_injOn u (by exact_mod_cast (show u ≠ 0 by linarith)) _ B.lowest h₂

theorem kernel (hu : 1 < u) (h : InColumns (R := R) α ρ τ)
    (j : τ.IntertwiningMap σ) (x : U) (hz : T (j x) = 0) : B.source (j x) = 0 := by
  apply B.injective hu (B.span_image h j x) (Submodule.zero_mem _)
  exact (LinearMap.congr_fun B.stages (j x)).trans ((congrArg B.target hz).trans
    ((map_zero B.target).trans (map_zero B.integral).symm))

#print axioms kernel
end TwoLines
end ClassicalFPP.SectionSix.IntegralDatum
