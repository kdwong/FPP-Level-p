import ClassicalFPP.PositiveSphere

/-! A nonzero positive semidefinite eigenform on an invariant subspace. -/
noncomputable section
open Set Metric
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 1900
namespace ClassicalFPP.PositiveResolvent

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable [FiniteDimensional ℝ V]

/-- Reduction to a compact set of evaluations. The particular norms
chosen on the two spaces play no role in the assertion. -/
theorem exists_eigenform (D : Module.End ℝ (LinearMap.BilinForm ℝ V))
    (S : Submodule ℝ (LinearMap.BilinForm ℝ V))
    (hm : ∀ B : LinearMap.BilinForm ℝ V, (∀ x, 0 ≤ B x x) → ∀ x, B x x = 0 → 0 ≤ D B x x)
    (hi : ∀ B ∈ S, D B ∈ S)
    {W : LinearMap.BilinForm ℝ V} (hs : W ∈ S) (hw : ∀ x, x ≠ 0 → 0 < W x x)
    {P : LinearMap.BilinForm ℝ V} {q : V} (hq : 0 < P q q) {d : ℝ} (hP : D P = d • P) :
    ∃ B ∈ S, B ≠ 0 ∧ (∀ x, 0 ≤ B x x) ∧ ∃ a : ℝ, d ≤ a ∧ D B = a • B := by
  let v := (Module.finBasis ℝ V).equivFun
  letI : NormedAddCommGroup V := NormedAddCommGroup.induced V _ v.toAddMonoidHom v.injective
  letI : NormedSpace ℝ V := NormedSpace.induced ℝ V _ v.toLinearMap
  let b := (Module.finBasis ℝ (LinearMap.BilinForm ℝ V)).equivFun
  letI : NormedAddCommGroup (LinearMap.BilinForm ℝ V) :=
    NormedAddCommGroup.induced _ _ b.toAddMonoidHom b.injective
  letI : NormedSpace ℝ (LinearMap.BilinForm ℝ V) := NormedSpace.induced ℝ _ _ b.toLinearMap
  let Y := sphere (0 : V) 1
  let e (x : ↥Y) := diagonal x.val
  have he : Continuous fun z : ↥Y × LinearMap.BilinForm ℝ V ↦ e z.1 z.2 :=
    diagonal_continuous (LinearMap.id : Module.End ℝ (LinearMap.BilinForm ℝ V)) continuous_subtype_val
  have hmin : Minimum e D := fun B h x hx ↦ hm B (sphere_nonnegative h) x.val hx
  have hp (x : ↥Y) : 0 < e x W := by
    apply hw
    intro h
    have hx := x.property
    simp only [Y,mem_sphere,dist_zero_right,h,norm_zero,zero_ne_one] at hx
  have hq' : q ≠ 0 := by intro h; simp [h] at hq
  have hq'' : 0 < e ⟨_,on_sphere hq'⟩ P := by
    change 0 < P (‖q‖⁻¹ • q) (‖q‖⁻¹ • q)
    rw [map_smul P, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul]
    have ht := inv_pos.mpr (norm_pos_iff.mpr hq')
    exact mul_pos ht (mul_pos ht hq)
  obtain ⟨B,hB,hn,hb,ha⟩ := exists_eigenvector e D d S W he hmin hi hs hp hq'' hP
  exact ⟨B,hB,hn,sphere_nonnegative hb,ha⟩

end ClassicalFPP.PositiveResolvent
