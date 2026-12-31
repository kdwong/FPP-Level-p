import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneTensorExtension

/-! Extension and uniqueness from the positive determinant subgroup. -/
noncomputable section
open Module Representation Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

namespace ClassicalFPP.SectionSeven.ParityTensor
variable {V Y W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup W] [Module ℂ W] {s : End ℂ V} {t : End ℂ Y}


variable {K H : Type} [Group K] [Group H] {χ : K →* ℤˣ} {ψ : H →* ℤˣ}
    {ρ : Representation ℂ K V} {σ : Representation ℂ H Y}
    {F : Type} [AddCommGroup F] [Module ℂ F] {α : Representation ℂ K F}
    {r : K} (R : Reflection χ r)


variable {e : Y →ₗ[ℂ] V} {j : K →* H} {γ : Representation ℂ H F}
    (T : Orientation χ ρ) (U : Orientation ψ σ) (hu : Preserves U.op T.op e)


variable {E I J : Type} [AddCommGroup E] [Module ℂ E] [Group I] [Group J]
    {β : Representation ℂ I W} {τ : Representation ℂ J E}
    {p : J →* H} {q : J →* I} {u : H → J}
    {g : E →ₗ[ℂ] V ⊗[ℂ] W} {f : E →ₗ[ℂ] Y ⊗[ℂ] W}

variable (hj : ∀ k, ψ (j k) = χ k)

    (he : ∀ k y, e (σ (j k) y) = ρ k (e y))
    (hd : ∀ y, (∀ t, e (σ t y) = 0) → y = 0)
    (hg : ∀ k, χ k = 1 → ∀ x, g (τ (u (j k)) x) = (ρ k).rTensor W (g x))
    (hs : ∀ x, (∀ t, ψ t = 1 → g (τ (u t) x) = 0) → x = 0)
    (hm : ∀ a b, ψ a = 1 → ψ b = 1 → u (a*b) = u a * u b)
    (hr : AmbientRestriction j ρ σ e ψ (fun h ↦ τ (u h)))

include R hu hj he hd hg hs hm hr in
theorem positive_embedding :
    ∃ f : E →ₗ[ℂ] Y ⊗[ℂ] W, Function.Injective f ∧ (∀ x, e.rTensor W (f x) = g x) ∧
      ∀ h, ψ h = 1 → ∀ x, f (τ (u h) x) = (σ h).rTensor W (f x) := by
  have h₀ := separates_positive R hj he hd
  obtain ⟨f,hf⟩ := extension R T U hu _ hj hr h₀ g hg
  refine ⟨f,(injective_iff_map_eq_zero f).mpr ?_,fun x ↦ ?_,?_⟩
  · intro x hx
    apply hs
    intro t ht
    rw [← hf _ t ht,hx,map_zero,map_zero]
  · have eu : u 1 = 1 := by
      have h := hm 1 1 (map_one ψ) (map_one ψ)
      rw [one_mul] at h
      exact mul_left_cancel (show u 1 * u 1 = u 1 * 1 by rw [← h,mul_one])
    have h := hf x 1 (map_one ψ)
    rw [eu,map_one,map_one,End.one_apply] at h
    simpa only [show (1 : End ℂ Y) = LinearMap.id from rfl,LinearMap.rTensor_id,
      LinearMap.id_apply] using h
  intro t ht x
  apply sub_eq_zero.mp
  apply tensor_separates e h₀
  intro b hb
  rw [map_sub,map_sub,hf _ b hb,← End.mul_apply,← map_mul,← hm b t hb ht,
    ← hf _ (b*t) (by rw [map_mul,hb,ht,one_mul]),map_mul σ,LinearMap.rTensor_mul,
    End.mul_apply,sub_self]

#print axioms positive_embedding
end ClassicalFPP.SectionSeven.ParityTensor
