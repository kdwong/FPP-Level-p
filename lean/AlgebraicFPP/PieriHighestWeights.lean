import AlgebraicFPP.PieriHighestForm

/-! Diagonal restrictions of the coefficient at a highest line. -/
noncomputable section
open Finset
open scoped ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace UnitaryPieri

variable {V W X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X]
variable {I : Type} [Fintype I] [DecidableEq I]
  (b : I → I → (W →ₗ[ℂ] V)) (g : PositiveForm V)
local notation "EndV" => Module.End ℂ V
local notation "EndW" => Module.End ℂ W

theorem dual_of_commuting {T M : EndV} {t z : ℂ} {x : V}
    (h : HighestGrade T t x) {φ : Module.Dual ℂ V} (hφ : HighestGrade.IsDual T t x φ)
    (hc : T * M = M * T) (he : M x = z • x) (y : V) :
    φ (M y) = z * φ y := by
  have hf : ∀ u, u ∈ LinearMap.ker (φ.comp M - z • φ) := by
    apply h.2
    · rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.comp_apply,he,
        map_smul,LinearMap.smul_apply,sub_self]
    intro a ha v hv
    have hv' : T (M v) = a • M v := by
      rw [← Module.End.mul_apply,hc,Module.End.mul_apply,hv,map_smul]
    rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.smul_apply,
      hφ.2 a ha _ hv',hφ.2 a ha _ hv,smul_zero,sub_zero]
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hf y))

theorem functional_bound {N : EndW} {t : ℂ} {u : W} (h : HighestGrade N t u)
    (l : Module.Dual ℂ W) (z : ℂ) (he : ∀ y, l (N y) = z * l y)
    {y : W} (hn : l y ≠ 0) : z.re ≤ t.re := by
  by_contra! hz
  have hl (s : ℂ) (hs : s.re ≤ t.re) (v : W) (hv : N v = s • v) :
      v ∈ LinearMap.ker l := by
    have e := he v
    rw [hv,map_smul,smul_eq_mul] at e
    have hd : s ≠ z := fun h ↦ hz.not_ge (h ▸ hs)
    exact LinearMap.mem_ker.mpr (Classical.byContradiction fun hm ↦ hd (mul_right_cancel₀ hm e))
  exact hn (LinearMap.mem_ker.mp (h.2 _ (hl t le_rfl u h.1) (fun s hs ↦ hl s hs.le) y))

/-- The coefficient raises the first index and lowers the second. -/
theorem Coefficient.diagonal {b : I → I → W →ₗ[ℂ] V}
    {M : EndV} {N : EndW} {i : I} (h : Coefficient b M N i i) (u v : I) (y : W) :
    b u v (N y) = M (b u v y) +
      ((if u = i then (1 : ℂ) else 0) - (if v = i then 1 else 0)) • b u v y := by
  rw [h u v y]
  by_cases e : u = i <;> by_cases e' : v = i <;> simp [e,e',sub_eq_add_neg]

theorem Coefficient.dual_diagonal {b : I → I → W →ₗ[ℂ] V}
    {M : EndV} {N : EndW} {i : I} (h : Coefficient b M N i i)
    {φ : Module.Dual ℂ V} {z : ℂ} (he : ∀ x, φ (M x) = z * φ x) (u v : I) (y : W) :
    φ (b u v (N y)) =
      (z + ((if u = i then (1 : ℂ) else 0) - (if v = i then 1 else 0))) * φ (b u v y) := by
  rw [h.diagonal,map_add,he,map_smul,smul_eq_mul,add_mul]

end UnitaryPieri

end ClassicalFPP
