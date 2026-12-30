import AlgebraicFPP.HighestGradeContraction

/-! Independence of the normalization of a dual highest vector. -/
noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 480000
namespace ClassicalFPP
namespace HighestGrade
variable {E V W : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {T : Module.End ℂ V} {t : ℂ} {v : V}

/-- On the maximal grade, an eigenfunctional is determined by its
value on a maximal vector. -/
theorem IsDual.proportional (h : HighestGrade T t v)
    {φ : Module.Dual ℂ V} (hφ : IsDual T t v φ) (l : Module.Dual ℂ V)
    (hl : ∀ x, l (T x) = t * l x) : l = l v • φ := by
  have hr : ∀ y, y ∈ LinearMap.ker (l - l v • φ) := by
    apply h.2
    · rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,hφ.1,smul_eq_mul,mul_one,sub_self]
    intro z hz y hy
    have hn : z ≠ t := fun e ↦ hz.ne (congrArg Complex.re e)
    have he := hl y
    rw [hy,map_smul,smul_eq_mul] at he
    have h₀ : l y = 0 := (mul_eq_zero.mp
      ((sub_mul z t (l y)).trans (sub_eq_zero.mpr he))).resolve_left (sub_ne_zero.mpr hn)
    rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,hφ.2 z hz y hy,h₀,smul_zero,sub_self]
  exact sub_eq_zero.mp (LinearMap.ext fun y ↦ LinearMap.mem_ker.mp (hr y))

/-- Rescaling the argument of a tensor map absorbs the normalization
of its highest coefficient. -/
theorem IsDual.realizes (h : HighestGrade T t v)
    {φ : Module.Dual ℂ V} (hφ : IsDual T t v φ) (l : Module.Dual ℂ V)
    (hl : ∀ x, l (T x) = t * l x) (f : W →ₗ[ℂ] V ⊗[ℂ] E)
    (x : W) {w : E} (he : contract l (f x) = w) :
    ∃ y, contract φ (f y) = w := by
  have hem : contract (l v • φ) = (l v) • (contract φ : V ⊗[ℂ] E →ₗ[ℂ] E) := by
    apply TensorProduct.ext'
    intro a b
    rw [contract_tmul,LinearMap.smul_apply,LinearMap.smul_apply,contract_tmul,smul_assoc]
  have hw := hφ.proportional h l hl
  have hg : (l v) • contract φ (f x) = w :=
    (LinearMap.congr_fun hem.symm (f x)).trans
      ((congrArg (fun z : Module.Dual ℂ V ↦ contract z (f x)) hw.symm).trans he)
  exact ⟨l v • x,by rw [map_smul,map_smul]; exact hg⟩

end HighestGrade

end ClassicalFPP
