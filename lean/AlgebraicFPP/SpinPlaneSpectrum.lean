import ClassicalFPP.SectionSevenLineFactors

/-! The spectral support of plane generators and their tensor products. -/

noncomputable section
open Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven.Axes

variable {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- Every linear functional vanishing on the eigenspaces with eigenvalues
in the indicated set is zero. -/
def EigenSpanning (T : End ℂ U) (P : ℂ → Prop) : Prop :=
  ∀ l : Dual ℂ U, (∀ x z, T x = z • x → P z → l x = 0) → l = 0

namespace EigenSpanning

variable {P Q R : ℂ → Prop} {T : End ℂ U} {S : End ℂ V}

theorem half (h : ∀ x, T (T x) = (1/4 : ℂ) • x)
    (hp : P (1/2)) (hm : P (-(1/2))) : EigenSpanning T P := by
  intro l hl
  apply LinearMap.ext
  intro x
  have e₁ := hl (T x + (1/2 : ℂ) • x) (1/2) (by
    rw [map_add,map_smul,h,smul_add,smul_smul,add_comm]
    norm_num) hp
  have e₂ := hl (T x - (1/2 : ℂ) • x) (-(1/2)) (by
    rw [map_sub,map_smul,h,smul_sub,smul_smul,neg_smul]
    norm_num
    <;> abel) hm
  rw [map_add,map_smul,smul_eq_mul] at e₁
  rw [map_sub,map_smul,smul_eq_mul] at e₂
  change l x = 0
  linear_combination e₁ - e₂

theorem vector (h : ∀ x, T (T (T x)) = T x)
    (hz : P 0) (hp : P 1) (hm : P (-1)) : EigenSpanning T P := by
  intro l hl
  apply LinearMap.ext
  intro x
  have e₀ := hl (x - T (T x)) 0 (by rw [map_sub,h,sub_self,zero_smul]) hz
  have e₁ := hl (T (T x) + T x) 1 (by rw [map_add,h,one_smul,add_comm]) hp
  have e₂ := hl (T (T x) - T x) (-1) (by rw [map_sub,h,neg_smul,one_smul,neg_sub]) hm
  rw [map_sub] at e₀
  rw [map_add] at e₁
  rw [map_sub] at e₂
  change l x = 0
  linear_combination e₀ + (1/2) * e₁ + (1/2) * e₂

theorem tensor (h : EigenSpanning T P) (g : EigenSpanning S Q)
    {A : End ℂ (U ⊗[ℂ] V)}
    (ha : ∀ x y, A (x ⊗ₜ[ℂ] y) = T x ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] S y)
    (hp : ∀ z w, P z → Q w → R (z+w)) : EigenSpanning A R := by
  intro l hl
  have hx (x : U) (z : ℂ) (he : T x = z • x) (hz : P z) :
      l.comp (TensorProduct.mk ℂ U V x) = 0 := by
    apply g
    intro y w hf hw
    change l (x ⊗ₜ[ℂ] y) = 0
    refine hl _ _ ?_ (hp z w hz hw)
    rw [ha,he,hf,← TensorProduct.smul_tmul',TensorProduct.tmul_smul,add_smul]
  have hy (y : V) : l.comp ((TensorProduct.mk ℂ U V).flip y) = 0 := by
    apply h
    intro x z he hz
    exact LinearMap.congr_fun (hx x z he hz) y
  apply TensorProduct.ext'
  intro x y
  exact LinearMap.congr_fun (hy y) x

theorem transport (h : EigenSpanning T P) (e : U ≃ₗ[ℂ] V)
    (he : ∀ x, S (e x) = e (T x)) : EigenSpanning S P := by
  intro l hl
  have hz : l.comp e.toLinearMap = 0 := by
    apply h
    intro x z hx hp
    exact hl (e x) z (by rw [he,hx,map_smul]) hp
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  exact LinearMap.congr_fun hz x

theorem eigen (h : EigenSpanning T P) {l : Dual ℂ U} (hl : l ≠ 0) {z : ℂ}
    (he : ∀ x, l (T x) = z * l x) : P z := by
  by_contra hn
  apply hl
  apply h
  intro x w hx hw
  have e := he x
  rw [hx,map_smul,smul_eq_mul] at e
  exact (mul_eq_zero.mp ((sub_mul w z (l x)).trans (sub_eq_zero.mpr e))).resolve_left
    (sub_ne_zero.mpr (fun eq ↦ hn (eq ▸ hw)))

end EigenSpanning

end ClassicalFPP.SectionSeven.Axes
