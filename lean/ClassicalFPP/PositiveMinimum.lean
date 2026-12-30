import ClassicalFPP.PositiveForms

/-! The positive minimum principle and invariance of the radical. -/
noncomputable section
open Set Metric
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 1900
namespace ClassicalFPP.PositiveResolvent

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem null_cross {B : LinearMap.BilinForm ℝ V} (hb : ∀ v, 0 ≤ B v v)
    {x : V} (hx : B x x = 0) (y : V) : B x y + B y x = 0 := by
  have h (t : ℝ) : 0 ≤ B y y + t*(B x y + B y x) := by
    have ht := hb (y + t • x)
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul,hx,mul_zero] at ht
    linarith
  by_contra hn
  have ht := h (-(B y y + 1) / (B x y + B y x))
  rw [div_mul_cancel₀ _ hn] at ht
  linarith

theorem null_ker {B : LinearMap.BilinForm ℝ V} (hs : LinearMap.BilinForm.IsSymm B)
    (hb : ∀ v, 0 ≤ B v v) {x : V} (hx : B x x = 0) : x ∈ LinearMap.ker B := by
  apply LinearMap.mem_ker.mpr
  ext y
  change B x y = 0
  linarith only [null_cross hb hx y,hs.eq x y]

theorem ker_null {B : LinearMap.BilinForm ℝ V} {x : V} (hx : x ∈ LinearMap.ker B) :
    B x x = 0 := by rw [LinearMap.mem_ker.mp hx]; rfl

variable {ι : Type*} [Fintype ι] (A : ι → Module.End ℝ V)
  (p l : ι → ℝ)

theorem diffusion_null {B : LinearMap.BilinForm ℝ V} (hb : ∀ v, 0 ≤ B v v)
    {x : V} (hx : B x x = 0) :
    diffusion A p l B x x = ∑ i, p i * (2 * B (A i x) (A i x)) := by
  rw [diffusion_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [second_apply,add_comm (B (A i (A i x)) x),null_cross hb hx,
    add_comm (B (A i x) x),null_cross hb hx,zero_add,mul_zero,add_zero]

theorem diffusion_minimum (hp : ∀ i, 0 < p i) {B : LinearMap.BilinForm ℝ V} (hb : ∀ v, 0 ≤ B v v)
    {x : V} (hx : B x x = 0) : 0 ≤ diffusion A p l B x x := by
  rw [diffusion_null A p l hb hx]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i).le
    (mul_nonneg (by norm_num) (hb _))

theorem invariant_ker (hp : ∀ i, 0 < p i) {B : LinearMap.BilinForm ℝ V}
    (hs : LinearMap.BilinForm.IsSymm B) (hb : ∀ v, 0 ≤ B v v)
    {s : ℝ} (he : diffusion A p l B = s • B) :
    ∀ i, ∀ x ∈ LinearMap.ker B, A i x ∈ LinearMap.ker B := by
  intro i x hx
  have hz := diffusion_null A p l hb (ker_null hx)
  rw [he,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,ker_null hx,mul_zero] at hz
  have hu := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (f := fun j ↦ p j * (2 * B (A j x) (A j x)))
    (fun j _ ↦ mul_nonneg (hp j).le (mul_nonneg (by norm_num) (hb _)))).mp hz.symm i
      (Finset.mem_univ _)
  exact null_ker hs hb ((mul_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left
    (hp i).ne')).resolve_left (by norm_num))

end ClassicalFPP.PositiveResolvent
