import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneResidualColumns

/-! Frobenius evaluation in the presence of a residual coefficient of
arbitrary dimension. -/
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

include R hu in
theorem finite_extension [FiniteDimensional ℂ F] (hf : FullFrobenius j ρ σ e γ)
    (g : F →ₗ[ℂ] V ⊗[ℂ] W) (hg : ∀ k, χ k = 1 → ∀ v, g (γ (j k) v) = (ρ k).rTensor W (g v))
    (v : F) :
    ∃ z : Y ⊗[ℂ] W, ∀ h, ψ h = 1 → e.rTensor W ((σ h).rTensor W z) = g (γ h v) := by
  let b := Module.Free.chooseBasis ℂ W
  obtain ⟨s,hs⟩ := finite_maps b g
  have he (a : Module.Free.ChooseBasisIndex ℂ W) :
      ∀ k, χ k = 1 → ∀ u, (LinearMap.tensorComponent (b.coord a) ∘ₗ g) (γ (j k) u) =
        ρ k ((LinearMap.tensorComponent (b.coord a) ∘ₗ g) u) := by
    intro k hk u
    simp only [LinearMap.comp_apply,hg k hk,LinearMap.rTensor,LinearMap.tensorComponent_map,
      LinearMap.comp_id]
  choose f hn h₀ using fun a ↦ positive_extension R T U hu hf _ (he a)
  refine ⟨∑ a ∈ s, (f a v) ⊗ₜ[ℂ] b a,fun h hh ↦ ?_⟩
  rw [map_sum,map_sum,← hs (γ h v)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,← hn a h hh,h₀]
  rfl

variable {E : Type} [AddCommGroup E] [Module ℂ E] (t : H → End ℂ E)

def AmbientRestriction (j : K →* H) (ρ : Representation ℂ K V) (σ : Representation ℂ H Y)
    (e : Y →ₗ[ℂ] V) (ψ : H →* ℤˣ) (t : H → End ℂ E) :=
  ∀ x, ∃ (F : Type) (_a : AddCommGroup F) (_m : Module ℂ F)
    (_d : FiniteDimensional ℂ F) (γ : Representation ℂ H F) (a : F →ₗ[ℂ] E) (v : F),
      FullFrobenius j ρ σ e γ ∧ (∀ h, ψ h = 1 → ∀ u, a (γ h u) = t h (a u)) ∧ a v = x

include R hu in
theorem extension (hj : ∀ k, ψ (j k) = χ k) (hr : AmbientRestriction j ρ σ e ψ t)
    (hd : ∀ y, (∀ h, ψ h = 1 → e (σ h y) = 0) → y = 0)
    (g : E →ₗ[ℂ] V ⊗[ℂ] W)
    (hg : ∀ k, χ k = 1 → ∀ x, g (t (j k) x) = (ρ k).rTensor W (g x)) :
    ∃ f : E →ₗ[ℂ] Y ⊗[ℂ] W, ∀ x h, ψ h = 1 →
      e.rTensor W ((σ h).rTensor W (f x)) = g (t h x) := by
  have aux (x : E) : ∃ z, ∀ h, ψ h = 1 →
      e.rTensor W ((σ h).rTensor W z) = g (t h x) := by
    obtain ⟨F,_,_,_,γ,a,v,hf,ha,rfl⟩ := hr x
    obtain ⟨z,hz⟩ := finite_extension R T U hu hf (g.comp a)
      (fun k hk u ↦ by rw [LinearMap.comp_apply,ha _ ((hj k).trans hk),hg k hk];rfl) v
    exact ⟨z,fun h hh ↦ (hz h hh).trans (congrArg g (ha h hh v))⟩
  choose f hf using aux
  refine ⟨{toFun := f, map_add' := ?_,map_smul' := ?_},hf⟩
  · intro x y
    apply sub_eq_zero.mp
    apply tensor_separates e hd
    intro h hh
    rw [map_sub,map_sub,map_add,map_add,hf _ h hh,hf _ h hh,hf _ h hh,map_add,map_add,
      sub_self]
  intro c x
  apply sub_eq_zero.mp
  apply tensor_separates e hd
  intro h hh
  simp only [RingHom.id_apply,map_sub,map_smul,hf _ h hh,sub_self]

#print axioms extension
end ClassicalFPP.SectionSeven.ParityTensor
