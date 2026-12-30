import ClassicalFPP.PairedRowRadical

/-! The orthogonal roots with coefficient one at a prescribed coordinate. -/
noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace ClassicalFPP.SectionSix

variable {I V : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℂ V]
  (E : Type*) (e : Basis I ℂ V) (i : I)
local notation "J₀" => Finset.univ.erase i

/-- The roots with coefficient one at the given coordinate. -/
def incidentRoots : Finset V :=
  ((J₀).image (fun j ↦ e i - e j) ∪ (J₀).image (fun j ↦ e i + e j)) ∪
    (if Nonempty E then {e i} else ∅)

theorem mem_incidentRoots (v : V) :
    v ∈ incidentRoots E e i ↔
      (∃ j, j ≠ i ∧ e i - e j = v) ∨ (∃ j, j ≠ i ∧ e i + e j = v) ∨
        Nonempty E ∧ v = e i := by
  by_cases h : Nonempty E <;>
    simp [incidentRoots,h,or_assoc,or_left_comm,or_comm]

theorem incident_coordinate {v : V} (hv : v ∈ incidentRoots E e i) : e.repr v i = 1 := by
  rcases (mem_incidentRoots E e i v).mp hv with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩|⟨_,rfl⟩
  · simp [Basis.repr_self,Finsupp.single_apply,hj,hj.symm]
  · simp [Basis.repr_self,Finsupp.single_apply,hj,hj.symm]
  simp

theorem incident_signed {v : V} (hv : v ∈ incidentRoots E e i) :
    v ∈ compactRowCoordinateRoots E e ∧ -v ∈ compactRowCoordinateRoots E e := by
  have hn : v ≠ 0 := by
    intro hz
    have he := incident_coordinate E e i hv
    rw [hz,map_zero,Finsupp.zero_apply] at he
    exact zero_ne_one he
  refine ⟨⟨hn,?_⟩,⟨neg_ne_zero.mpr hn,?_⟩⟩
  · rcases (mem_incidentRoots E e i v).mp hv with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩|⟨h,rfl⟩
    · exact .inr ⟨i,j,hj.symm,.inl rfl⟩
    · exact .inr ⟨i,j,hj.symm,.inr (.inl rfl)⟩
    exact .inl ⟨h,i,.inl rfl⟩
  rcases (mem_incidentRoots E e i v).mp hv with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩|⟨h,rfl⟩
  · exact .inr ⟨j,i,hj,.inl (neg_sub _ _)⟩
  · exact .inr ⟨i,j,hj.symm,.inr (.inr rfl)⟩
  exact .inl ⟨h,i,.inr rfl⟩

theorem incident_cases {v : V} (hv : v ∈ compactRowCoordinateRoots E e)
    (hn : e.repr v i ≠ 0) : v ∈ incidentRoots E e i ∨ -v ∈ incidentRoots E e i := by
  rw [mem_incidentRoots,mem_incidentRoots]
  rcases hv.2 with ⟨h,j,rfl|rfl⟩|⟨j,k,hjk,rfl|rfl|rfl⟩
  · by_cases hji : j = i
    · exact .inl (.inr (.inr ⟨h,congrArg e hji⟩))
    simp [Finsupp.single_apply,hji,Ne.symm hji] at hn
  · by_cases hji : j = i
    · exact .inr (.inr (.inr ⟨h,by rw [hji,neg_neg]⟩))
    simp [Finsupp.single_apply,hji,Ne.symm hji] at hn
  · by_cases h : j = i
    · subst j
      exact .inl (.inl ⟨k,hjk.symm,rfl⟩)
    by_cases h' : k = i
    · subst k
      exact .inr (.inl ⟨j,hjk,(neg_sub _ _).symm⟩)
    simp [Finsupp.single_apply,h,h',Ne.symm h,Ne.symm h'] at hn
  · by_cases h : j = i
    · subst j
      exact .inl (.inr (.inl ⟨k,hjk.symm,rfl⟩))
    by_cases h' : k = i
    · subst k
      exact .inl (.inr (.inl ⟨j,hjk,add_comm _ _⟩))
    simp [Finsupp.single_apply,h,h',Ne.symm h,Ne.symm h'] at hn
  rw [neg_neg]
  by_cases h : j = i
  · subst j
    exact .inr (.inr (.inl ⟨k,hjk.symm,rfl⟩))
  by_cases h' : k = i
  · subst k
    exact .inr (.inr (.inl ⟨j,hjk,add_comm _ _⟩))
  simp [Finsupp.single_apply,h,h',Ne.symm h,Ne.symm h'] at hn

end ClassicalFPP.SectionSix
