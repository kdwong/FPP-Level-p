import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneTensorExtension

/-! Evaluation on the positive component determines the entire compact picture. -/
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

structure CompactSquare
    (j : K →* H) (ρ : Representation ℂ K V) (σ : Representation ℂ H Y)
    (e : Y →ₗ[ℂ] V) (ψ : H →* ℤˣ) (p : J →* H) (q : J →* I) (u : H → J)
    (β : Representation ℂ I W) (τ : Representation ℂ J E)
    (g : E →ₗ[ℂ] V ⊗[ℂ] W) : Prop where
  left : ∀ h, ψ h = 1 → p (u h) = h
  right : ∀ h, ψ h = 1 → q (u h) = 1
  linear : ∀ k y, e (σ (j k) y) = ρ k (e y)
  separating : ∀ y, (∀ t, e (σ t y) = 0) → y = 0
  coupled : ∀ c k, p c = j k → ∀ x, g (τ c x) = TensorProduct.map (ρ k) (β (q c)) (g x)
  detects : ∀ x, (∀ c, g (τ c x) = 0) → x = 0

variable (hj : ∀ k, ψ (j k) = χ k)
    (C : CompactSquare j ρ σ e ψ p q u β τ g)
    (hf : ∀ x h, ψ h = 1 → e.rTensor W ((σ h).rTensor W (f x)) = g (τ (u h) x))

include C hf in
theorem CompactSquare.formula (x : E) (c : J) (k : K) (h : H)
    (hh : ψ h = 1) (hc : p c = j k * h) :
    g (τ c x) = e.rTensor W (TensorProduct.map (σ (p c)) (β (q c)) (f x)) := by
  have hm : p (c * (u h)⁻¹) = j k := by rw [map_mul,map_inv,C.left h hh,hc,mul_inv_cancel_right]
  have h₀ := C.coupled (c * (u h)⁻¹) k hm (τ (u h) x)
  rw [← End.mul_apply,← map_mul,inv_mul_cancel_right,map_mul q,map_inv,C.right h hh,
    inv_one,mul_one,← hf x h hh] at h₀
  rw [h₀,hc]
  have eq : (TensorProduct.map (ρ k) (β (q c))).comp
      ((e.rTensor W).comp ((σ h).rTensor W)) = (e.rTensor W).comp
        (TensorProduct.map (σ (j k * h)) (β (q c))) := by
    apply TensorProduct.ext'
    intro y w
    simp only [LinearMap.comp_apply,LinearMap.rTensor_tmul,TensorProduct.map_tmul,
      map_mul,End.mul_apply,C.linear]
  exact LinearMap.congr_fun eq _

include R hj C hf in
theorem CompactSquare.compact (x : E) (c : J) :
    g (τ c x) = e.rTensor W (TensorProduct.map (σ (p c)) (β (q c)) (f x)) := by
  rcases Int.units_eq_one_or (ψ (p c)) with h|h
  · exact C.formula hf x c 1 (p c) h (by rw [map_one,one_mul])
  apply C.formula hf x c r (j r * p c)
  · rw [map_mul,hj,R.sign,h,Int.units_mul_self]
  rw [← mul_assoc,← map_mul,R.square,map_one,one_mul]

include R hj C hf in
theorem CompactSquare.intertwines (c : J) (x : E) :
    f (τ c x) = TensorProduct.map (σ (p c)) (β (q c)) (f x) := by
  apply sub_eq_zero.mp
  apply tensor_separates e (separates_positive R hj C.linear C.separating)
  intro h hh
  rw [map_sub,map_sub,hf _ h hh,← End.mul_apply,← map_mul,C.compact R hj hf,
    map_mul p,map_mul q,C.left h hh,C.right h hh,one_mul]
  have ha : TensorProduct.map (σ (h * p c)) (β (q c)) =
      ((σ h).rTensor W).comp (TensorProduct.map (σ (p c)) (β (q c))) := by
    apply TensorProduct.ext'
    intro y w
    simp only [LinearMap.comp_apply,LinearMap.rTensor_tmul,TensorProduct.map_tmul,map_mul,
      End.mul_apply]
  rw [ha,LinearMap.comp_apply,sub_self]

include R hj C hf in
theorem CompactSquare.injective : Function.Injective f := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  exact C.detects x fun c ↦ by rw [C.compact R hj hf,hx,map_zero,map_zero]

#print axioms CompactSquare.intertwines
#print axioms CompactSquare.injective
end ClassicalFPP.SectionSeven.ParityTensor
