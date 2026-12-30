import ClassicalFPP.PairedIncidentRoots

/-! The coefficient of the full radical root sum in a fixed orthogonal coordinate. -/
noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace ClassicalFPP.SectionSix

variable {I V : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℂ V]
  (E : Type*) (e : Basis I ℂ V) (i : I)
local notation "J₀" => Finset.univ.erase i

/-- The signed contribution of a root of real grade x. -/
def gradeSign (x : ℝ) : ℂ := (if 0 < x then 1 else 0) - (if x < 0 then 1 else 0)

theorem gradeSign_neg (x : ℝ) : gradeSign (-x) = -gradeSign x := by
  simp only [gradeSign,neg_pos,neg_lt_zero,neg_sub]

theorem incident_trace {ι : Type*} [Fintype ι] (r : ι → V)
    (hi : Function.Injective r) (hr : Set.range r = compactRowCoordinateRoots E e)
    (g : V →ₗ[ℂ] ℂ) :
    e.repr (∑ a ∈ Finset.univ.filter (fun a ↦ 0 < (g (r a)).re), r a) i =
      ∑ v ∈ incidentRoots E e i, gradeSign (g v).re := by
  let T := incidentRoots E e i
  let f (v : V) := if 0 < (g v).re then e.repr v i else 0
  let U := Finset.univ.image r
  have he (v : V) : v ∈ U ↔ v ∈ compactRowCoordinateRoots E e := by
    rw [← hr]
    simp [U,Set.mem_range]
  have hs : T ∪ T.image Neg.neg ⊆ U := by
    intro v hv
    rw [he]
    rcases Finset.mem_union.mp hv with hv|hv
    · exact (incident_signed E e i hv).1
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    exact (incident_signed E e i hx).2
  have hd : Disjoint T (T.image Neg.neg) := by
    rw [Finset.disjoint_left]
    intro v hv hn
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hn
    have hx' := incident_coordinate E e i hv
    rw [map_neg,Finsupp.neg_apply,incident_coordinate E e i hx] at hx'
    norm_num at hx'
  have hsum : (∑ v ∈ T ∪ T.image Neg.neg, f v) = ∑ v ∈ U, f v := by
    apply Finset.sum_subset hs
    intro v hv hn
    have hz : e.repr v i = 0 := by
      by_contra h
      apply hn
      rcases incident_cases E e i ((he v).mp hv) h with ht|ht
      · exact Finset.mem_union_left _ ht
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨-v,ht,neg_neg v⟩)
    simp [f,hz]
  rw [map_sum,Finsupp.finsetSum_apply,Finset.sum_filter]
  change ∑ a, f (r a) = _
  rw [← Finset.sum_image (s := Finset.univ) (f := f) hi.injOn,← hsum,
    Finset.sum_union hd,Finset.sum_image neg_injective.injOn,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  simp only [f,map_neg,Finsupp.neg_apply,incident_coordinate E e i hv,
    Complex.neg_re,neg_pos,gradeSign,sub_eq_add_neg,neg_ite,neg_zero]

end ClassicalFPP.SectionSix
