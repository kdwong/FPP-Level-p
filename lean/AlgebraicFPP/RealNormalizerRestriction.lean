import SharedGK.Modules.Basic

/-! The action of a reflection on an irreducible restriction. -/
noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace SectionNine.TwoComponents

variable {K L U V W : Type} [Group K] [Group L]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]

private theorem act_twice (ρ : Representation ℂ K V) (r : K) (hr : r * r = 1) :
    Function.Involutive (ρ r) := by
  intro v
  have h := DFunLike.congr_fun (map_mul ρ r r) v
  rw [hr,map_one] at h
  exact h.symm

/-- Conjugation by the nonidentity component normalizes the connected
action and every restriction of a compact representation. -/
theorem reflected_normalizer (j : L →* K)
    (d : K →* ℂ) (hdj : ∀ k, d (j k) = 1) (hj : ∀ k, d k = 1 → ∃ a, j a = k)
    (r : K) (hr : r * r = 1) (hdr : d r = -1)
    (ρ : Representation ℂ K V) (σ : Representation ℂ L W)
    (J : Representation.IntertwiningMap (ρ.comp j) σ) (hJ : Function.Bijective J)
    (π : Representation ℂ K U) :
    ∃ (α : L → L) (e : W ≃ₗ[ℂ] W) (t : U ≃ₗ[ℂ] U),
      (∀ k, j (α k) = r * j k * r) ∧
      Function.Involutive e ∧ (∀ v, e (J v) = J (ρ r v)) ∧
      (∀ k w, e (σ (α k) w) = σ k (e w)) ∧
      ∀ k u, t (π (j k) u) = π (j (α k)) (t u) := by
  choose α hα using fun k ↦ hj (r * j k * r) (by rw [map_mul,map_mul,hdr,hdj]; norm_num)
  let q := LinearEquiv.ofBijective J.toLinearMap hJ
  let e := q.symm.trans ((LinearEquiv.ofInvolutive (ρ r) (act_twice ρ r hr)).trans q)
  have hq (v : V) : e (J v) = J (ρ r v) := by
    change q (ρ r (q.symm (q v))) = q (ρ r v)
    rw [q.symm_apply_apply]
  refine ⟨α,e,LinearEquiv.ofInvolutive (π r) (act_twice π r hr),hα,?_,hq,?_,?_⟩
  · intro w
    obtain ⟨v,rfl⟩ := hJ.2 w
    rw [hq,hq,act_twice ρ r hr v]
  · intro k w
    obtain ⟨v,rfl⟩ := hJ.2 w
    have he (a : L) (z : V) : J (ρ (j a) z) = σ a (J z) :=
      LinearMap.congr_fun (J.isIntertwining' a) z
    rw [← he,hq,hq,← he,hα]
    have h : r * (r * j k * r) = j k * r := by rw [← mul_assoc,← mul_assoc,hr,one_mul]
    exact congrArg J (DFunLike.congr_fun
      ((map_mul ρ r (r * j k * r)).symm.trans ((congrArg ρ h).trans (map_mul ρ (j k) r))) v)
  · intro k u
    change π r (π (j k) u) = π (j (α k)) (π r u)
    rw [hα]
    have h : r * j k = r * j k * r * r := by rw [mul_assoc (r * j k),hr,mul_one]
    exact DFunLike.congr_fun
      ((map_mul π r (j k)).symm.trans ((congrArg π h).trans (map_mul π _ r))) u

end SectionNine.TwoComponents
end ClassicalFPP
