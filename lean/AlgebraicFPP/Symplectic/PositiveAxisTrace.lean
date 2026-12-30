import AlgebraicFPP.Symplectic.PositiveAxisRoots

/-! The trace of a positive grading on one Cartan axis, allowing all ties. -/

noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 2400

namespace ClassicalFPP.SymplecticSum
open SectionFour
variable {I V : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℂ V]
  (e : I → V) (x a : V →ₗ[ℂ] ℂ)
  (i : I) (hx : ∀ j, x (e j) = if j = i then 1 else 0)
  (hp : ∀ j, 0 < (a (e j)).re)

def entry (x a : V →ₗ[ℂ] ℂ) (v : V) := if 0 < (a v).re then x v else 0

def traceEntry (c : I → ℝ) (i : I) : ℂ :=
  (Fintype.card I : ℂ) + 1 + ∑ j, ((if c j < c i then (1 : ℂ) else 0) -
    (if c i < c j then (1 : ℂ) else 0))

include hx hp in
theorem sum_incident (he : Function.Injective e) (R : Finset V)
    (hR : ∀ v, v ∈ R ↔ v ∈ symplecticCoordinateRoots e) :
    (∑ v ∈ R, entry x a v) =
      (∑ j, entry x a (e i - e j)) + (∑ j, entry x a (e j - e i)) +
        (∑ j, entry x a (e i + e j)) := by
  have hs : incident e i ⊆ R := fun v h ↦ (hR v).mpr (incident_mem e i h)
  have h₀ : (∑ v ∈ incident e i, entry x a v) = ∑ v ∈ R, entry x a v := by
    apply Finset.sum_subset hs
    intro v hv hn
    unfold entry
    split
    next ha =>
      by_contra hx'
      exact hn (incident_of_nonzero e x a i hx hp ((hR v).mp hv) ha hx')
    rfl
  rw [← h₀,incident,Finset.sum_union (disjoint_plus e x a i hx hp),
    Finset.sum_union (disjoint_differences e x i hx)]
  have h₁ : Function.Injective (fun j ↦ e i - e j) :=
    fun _ _ h ↦ he (sub_right_inj.mp h)
  have h₂ : Function.Injective (fun j ↦ e j - e i) :=
    fun _ _ h ↦ he (sub_left_inj.mp h)
  have h₃ : Function.Injective (fun j ↦ e i + e j) :=
    fun _ _ h ↦ he (add_left_cancel h)
  rw [outgoing,incoming,plus, Finset.sum_image h₁.injOn, Finset.sum_image h₂.injOn,
    Finset.sum_image h₃.injOn]
  have hz : entry x a (e i - e i) = 0 := by simp [entry]
  have hA := Finset.sum_erase_add Finset.univ (fun j ↦ entry x a (e i - e j)) (Finset.mem_univ i)
  have hB := Finset.sum_erase_add Finset.univ (fun j ↦ entry x a (e j - e i)) (Finset.mem_univ i)
  rw [hz,add_zero] at hA hB
  rw [hA,hB]

include hx hp in
theorem sum_entry (he : Function.Injective e) (R : Finset V)
    (hR : ∀ v, v ∈ R ↔ v ∈ symplecticCoordinateRoots e) :
    (∑ v ∈ R, entry x a v) = traceEntry (fun j ↦ (a (e j)).re) i := by
  have h₁ (j : I) : entry x a (e i - e j) =
      if (a (e j)).re < (a (e i)).re then (1 : ℂ) else 0 := by
    by_cases h : j = i <;> simp [entry,hx,h,sub_pos]
  have h₂ (j : I) : entry x a (e j - e i) =
      -(if (a (e i)).re < (a (e j)).re then (1 : ℂ) else 0) := by
    by_cases h : j = i
    · subst j
      simp [entry]
    simp only [entry,map_sub,Complex.sub_re,sub_pos,hx,if_pos rfl,if_neg h,zero_sub]
    split <;> simp
  have h₃ (j : I) : entry x a (e i + e j) = 1 + (if j = i then (1 : ℂ) else 0) := by
    rw [entry,map_add,Complex.add_re,if_pos (add_pos (hp i) (hp j)),map_add,hx,hx,if_pos rfl]
  rw [sum_incident e x a i hx hp he R hR]
  simp only [h₁,h₂,h₃,traceEntry,Finset.sum_neg_distrib,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  abel

end ClassicalFPP.SymplecticSum
