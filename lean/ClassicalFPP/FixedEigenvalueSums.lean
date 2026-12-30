import ClassicalFPP.FixedEigencomponents

/-! Fixed linear combinations for a grading with repeated eigenvalues. -/
noncomputable section
open scoped Classical
namespace ClassicalFPP
set_option autoImplicit false
set_option maxHeartbeats 610000

variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]

/-- The coefficients may be changed independently on the distinct
eigenspaces, with zero coefficients required to stay zero. -/
theorem fixed_eigenvalue_sums (D a : Module.End ℂ V) (ha : ∀ v, D (a v) = a (D v))
    (w : ι → V) (z c y : ι → ℂ)
    (hw : ∀ i, D (w i) = z i • w i)
    (hf : a (∑ i, c i • w i) = ∑ i, c i • w i)
    (hc : ∀ i j, z i = z j → c i = c j)
    (hy : ∀ i j, z i = z j → y i = y j)
    (hzero : ∀ i, c i = 0 → y i = 0) :
    a (∑ i, y i • w i) = ∑ i, y i • w i := by
  letI : Fintype (Set.range z) := (Set.finite_range z).fintype
  let f : ι → Set.range z := fun i ↦ ⟨z i,i,rfl⟩
  let r (t : Set.range z) := Classical.choose t.property
  have hr (t : Set.range z) : z (r t) = t.val := Classical.choose_spec t.property
  let v (t : Set.range z) := ∑ i with f i = t, w i
  have he (b : ι → ℂ) (hb : ∀ i j, z i = z j → b i = b j) :
      ∑ i, b i • w i = ∑ t, b (r t) • v t := by
    rw [← Finset.sum_fiberwise Finset.univ f (fun i ↦ b i • w i)]
    apply Finset.sum_congr rfl
    intro t _
    rw [show v t = ∑ i with f i = t, w i from rfl,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := congrArg Subtype.val (Finset.mem_filter.mp hi).2
    rw [hb i (r t) (hi'.trans (hr t).symm)]
  have hv (t : Set.range z) : D (v t) = t.val • v t := by
    unfold v
    rw [map_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : z i = t.val := congrArg Subtype.val (Finset.mem_filter.mp hi).2
    rw [hw,hi']
  rw [he c hc] at hf
  rw [he y hy,map_sum]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : c (r t) = 0
  · rw [hzero _ h,zero_smul,map_zero]
  rw [map_smul,fixed_eigencomponents D a ha v Subtype.val (fun t ↦ c (r t))
    Subtype.val_injective hv hf t h]

end ClassicalFPP
