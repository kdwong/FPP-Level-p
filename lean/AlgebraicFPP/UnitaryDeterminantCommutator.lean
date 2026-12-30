import SharedGK.Modules.Basic

/-! Determinants of commuting lowering operators and compact commutators. -/
noncomputable section
open Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 510000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace UnitaryDeterminant
attribute [local instance 100] LieRing.ofAssociativeRing

variable {R V : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup V] [Module ℂ V]
  (ι : R →ₐ[ℂ] Module.End ℂ V) {I : Type} [Fintype I] [DecidableEq I]

private theorem commute_product (T : Module.End ℂ V) (f : I → R)
    (s : Finset I) (h : ∀ i ∈ s, ⁅T,ι (f i)⁆ = 0) : Commute T (ι (∏ i ∈ s, f i)) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,map_one]; exact Commute.one_right _
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,map_mul]
    have he := h a (Finset.mem_insert_self a s)
    rw [Ring.lie_def,sub_eq_zero] at he
    exact Commute.mul_right he (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- If the commutator vanishes outside one column, the commutator
with the determinant replaces that column by its commutator. -/
theorem column (M : Matrix I I R) (T : Module.End ℂ V) (k : I) (u : I → R)
    (h : ∀ i j, ⁅T,ι (M i j)⁆ = if j = k then ι (u i) else 0) :
    ⁅T,ι M.det⁆ = ι (M.updateCol k u).det := by
  simp only [det_apply,Units.smul_def,map_sum,map_zsmul,lie_sum,lie_zsmul]
  refine Finset.sum_congr rfl fun σ _ ↦ congrArg (fun a : Module.End ℂ V ↦
    (Equiv.Perm.sign σ : ℤ) • a) ?_
  let s := Finset.univ.erase k
  let f := fun i ↦ M (σ i) i
  have hc := commute_product ι T f s (fun i hi ↦ (h _ i).trans
    (if_neg (Finset.mem_erase.mp hi).1))
  have he : (∏ i ∈ s, M.updateCol k u (σ i) i) = ∏ i ∈ s, f i :=
    Finset.prod_congr rfl fun i hi ↦ Matrix.updateCol_ne (Finset.mem_erase.mp hi).1
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ (fun i ↦ M.updateCol k u (σ i) i) (Finset.mem_univ k),
    he,Matrix.updateCol_self,map_mul,map_mul]
  have hk := h (σ k) k
  rw [if_pos rfl,Ring.lie_def] at hk
  change ⁅T,ι (M (σ k) k) * ι (∏ i ∈ s, f i)⁆ = _
  rw [Ring.lie_def,← hk,sub_mul,mul_assoc,mul_assoc,mul_assoc,hc.eq]

/-- The corresponding identity for a single nonzero row. -/
theorem row (M : Matrix I I R) (T : Module.End ℂ V) (k : I) (u : I → R)
    (h : ∀ i j, ⁅T,ι (M i j)⁆ = if i = k then ι (u j) else 0) :
    ⁅T,ι M.det⁆ = ι (M.updateRow k u).det := by
  simpa only [det_transpose,updateCol_transpose] using
    column ι Mᵀ T k u (fun i j ↦ h j i)

end UnitaryDeterminant

end ClassicalFPP
