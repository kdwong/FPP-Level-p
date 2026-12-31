import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCompactSquare

/-! The compact embedding into the ambient induction. -/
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
    (C : CompactSquare j ρ σ e ψ p q u β τ g)

include R hj C in
theorem CompactSquare.target_separates (z : Y ⊗[ℂ] W)
    (hz : ∀ a, e.rTensor W (TensorProduct.map (σ (p a)) (β (q a)) z) = 0) : z = 0 := by
  apply tensor_separates e (separates_positive R hj C.linear C.separating)
  intro h hh
  have he := hz (u h)
  rw [C.left h hh,C.right h hh,map_one] at he
  exact he

include R hj C hu in
theorem CompactSquare.embedding (hr : AmbientRestriction j ρ σ e ψ (fun h ↦ τ (u h))) :
    ∃ f : E →ₗ[ℂ] Y ⊗[ℂ] W, Function.Injective f ∧ (∀ x, e.rTensor W (f x) = g x) ∧
      ∀ c x, f (τ c x) = TensorProduct.map (σ (p c)) (β (q c)) (f x) := by
  have h (k : K) (hk : χ k = 1) (x : E) :
      g (τ (u (j k)) x) = (ρ k).rTensor W (g x) := by
    have he := (hj k).trans hk
    rw [C.coupled _ k (C.left _ he), C.right _ he, map_one]
    rfl
  obtain ⟨f,hf⟩ := extension R T U hu _ hj hr (separates_positive R hj C.linear C.separating) g h
  refine ⟨f,C.injective R hj hf, fun x ↦ ?_,C.intertwines R hj hf⟩
  have he := C.compact R hj hf x 1
  rw [map_one,map_one,map_one,map_one,map_one,End.one_apply] at he
  simpa only [show (1 : End ℂ Y) = LinearMap.id from rfl,
    show (1 : End ℂ W) = LinearMap.id from rfl,TensorProduct.map_id,LinearMap.id_apply] using he.symm

#print axioms CompactSquare.embedding
#print axioms CompactSquare.target_separates
end ClassicalFPP.SectionSeven.ParityTensor
