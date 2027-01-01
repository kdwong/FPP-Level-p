import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagHarmonics
import ClassicalFPP.SectionSixRankOne

/-! Injectivity of the normalized end integral on the spherical coefficients of a column. -/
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

namespace EndRestriction
variable {G : Type} [Group G]



open Sphere
variable {d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {σ : Representation ℂ G V} {v : V} {ε : Dual ℂ V}
  {q : G → Option (Fin d) → ℂ} {u : ℝ}

theorem end_kernel (B : Sphere.Action (u : ℂ) σ v ε q) (hv : ∀ k, σ k v = v) (he : ε v = 1)
    (hs : ∀ w, (∀ k, ε (σ k w) = 0) → w = 0)
    (B' : Sphere.Action (-(u : ℂ)) σ v ε q) (A : Module.End ℂ V) (ha : A v = v)
    (hK : ∀ k, A.comp (σ k) = (σ k).comp A)
    (hH : A.comp (B.Γ (H d)) = (B'.Γ (H d)).comp A)
    (hu : (d : ℝ)/2 < u)
    (y : V) (hy : (fun k ↦ ε (σ k y)) ∈ harmonics q) (hz : A y = 0) : y = 0 := by
  obtain ⟨e,he₀,g,hg,eq⟩ := Submodule.mem_sup.mp hy
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp he₀
  have hf : LinearHarmonic σ ε q (y - c • v) := by
    have e₁ : (fun k ↦ ε (σ k (y - c • v))) = g := by
      funext k
      have h := congrFun eq k
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_one] at h
      simp only [map_sub,map_smul,hv,he,smul_eq_mul,mul_one,← h,add_sub_cancel_left]
    unfold LinearHarmonic
    rwa [e₁]
  have h := B.harmonic hv he hs B' A ha hK hH hf
  rw [map_sub A,hz,map_smul,ha] at h
  have eh := congrArg A h
  simp only [map_smul,map_sub,map_zero,ha,hz] at eh
  have hn : -(u : ℂ) + d / 2 ≠ 0 := by
    simpa only [Complex.ofReal_add,Complex.ofReal_neg,Complex.ofReal_natCast,
      Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_zero] using
      (Complex.ofReal_injective.ne (show -u + (d : ℝ)/2 ≠ 0 by linarith))
  exact sub_left_inj.mp (smul_right_injective V hn (h.symm.trans eh))

#print axioms end_kernel
end EndRestriction
end ClassicalFPP.SectionSix.IntegralDatum
