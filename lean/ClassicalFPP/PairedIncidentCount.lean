import ClassicalFPP.PairedIncidentTrace

/-! The long and short contributions to the radical half-sum in types B and D. -/
noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace ClassicalFPP.SectionSix

variable {I V : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℂ V]
  (E : Type*) (e : Basis I ℂ V) (i : I)
local notation "J₀" => Finset.univ.erase i

theorem incident_sum (f : V → ℂ) :
    (∑ v ∈ incidentRoots E e i, f v) =
      (∑ j ∈ (J₀), (f (e i - e j) + f (e i + e j))) +
      (if Nonempty E then f (e i) else 0) := by
  let d (j : I) := e i - e j
  let a (j : I) := e i + e j
  have hd : Function.Injective d := fun _ _ he ↦ e.injective (by exact sub_right_inj.mp he)
  have ha : Function.Injective a := fun _ _ he ↦ e.injective (add_left_cancel he)
  have hda : Disjoint ((J₀).image d) ((J₀).image a) := by
    rw [Finset.disjoint_left]
    intro v hv hw
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨k,_,he⟩ := Finset.mem_image.mp hw
    change e i + e k = e i - e j at he
    rw [sub_eq_add_neg] at he
    have hz := congrArg (fun x ↦ e.repr x j) (add_left_cancel he)
    by_cases hj : j = k
    · subst k
      norm_num at hz
    simp [Finsupp.single_apply,hj,Ne.symm hj] at hz
  have h0 : e i ∉ (J₀).image d ∪ (J₀).image a := by
    intro h
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨j,_,he⟩ := Finset.mem_image.mp h
      exact e.ne_zero j (sub_eq_self.mp he)
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp h
    exact e.ne_zero j (add_eq_left.mp he)
  have hx : Disjoint ((J₀).image d ∪ (J₀).image a)
      (if Nonempty E then {e i} else ∅) := by
    split <;> simp [h0]
  change (∑ v ∈ ((J₀).image d ∪ (J₀).image a) ∪
    (if Nonempty E then {e i} else ∅), f v) = _
  rw [Finset.sum_union hx,Finset.sum_union hda,Finset.sum_image hd.injOn,
    Finset.sum_image ha.injOn,Finset.sum_add_distrib]
  split_ifs <;> simp [d,a]

theorem orthogonal_radical_coefficient {ι : Type*} [Fintype ι] (r : ι → V)
    (hi : Function.Injective r) (hr : Set.range r = compactRowCoordinateRoots E e)
    (g : V →ₗ[ℂ] ℂ) :
    e.repr (∑ a ∈ Finset.univ.filter (fun a ↦ 0 < (g (r a)).re), r a) i =
      (∑ j ∈ (J₀), (gradeSign ((g (e i)).re - (g (e j)).re) +
        gradeSign ((g (e i)).re + (g (e j)).re))) +
      (if Nonempty E then gradeSign (g (e i)).re else 0) := by
  rw [incident_trace E e i r hi hr,incident_sum]
  simp only [map_sub,map_add,Complex.add_re,Complex.sub_re]

end ClassicalFPP.SectionSix
