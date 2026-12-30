import ClassicalFPP.SectionEightOrder
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Fin

/-! Positions of a repeated absolute site in an arbitrary increasing enumeration. -/
noncomputable section
open scoped Classical
namespace ClassicalFPP.SectionEight.Sites

variable {ι : Type*} (S : Sites ι)

/-- A singleton is fixed and a double site is interchanged with its partner. -/
def mate (i : ι) : ι :=
  if h : ∃ j, S.val j = -S.val i then h.choose else i

theorem mate_of_eq {i j : ι} (h : S.val j = -S.val i) : S.mate i = j := by
  have he : ∃ k, S.val k = -S.val i := ⟨j,h⟩
  rw [mate,dif_pos he]
  exact S.injective (he.choose_spec.trans h.symm)

theorem mate_ne {i : ι} (h : S.mate i ≠ i) : S.val (S.mate i) = -S.val i := by
  by_cases he : ∃ j, S.val j = -S.val i
  · rw [mate,dif_pos he]
    exact he.choose_spec
  exact False.elim (h (by rw [mate,dif_neg he]))

theorem mate_mate (i : ι) : S.mate (S.mate i) = i := by
  by_cases h : S.mate i = i
  · rw [h,h]
  exact S.mate_of_eq (by rw [S.mate_ne h,neg_neg])

theorem mate_radius (i : ι) : S.radius (S.mate i) = S.radius i := by
  by_cases h : S.mate i = i
  · rw [h]
  rw [radius,S.mate_ne h,abs_neg]
  rfl

def pairing : Equiv.Perm ι := ⟨S.mate,S.mate,S.mate_mate,S.mate_mate⟩

variable [Fintype ι] {n : ℕ}

theorem singleton_iff (i : ι) : (S.tie i).card = 1 ↔ S.mate i = i := by
  rw [S.small_iff_unique]
  constructor
  · exact fun h ↦ h _ (S.mate_radius i)
  intro h j hj
  by_contra hne
  have he := S.mate_of_eq (S.repeated hj.symm (Ne.symm hne)).1
  exact hne (he.symm.trans h)

def Ordered (e : ι ≃ Fin n) : Prop :=
  ∀ i j, e i ≤ e j → S.radius i ≤ S.radius j

theorem exists_order : ∃ e : ι ≃ Fin (Fintype.card ι), S.Ordered e := by
  let f := Fintype.equivFin ι
  let b := S.radius ∘ f.symm
  let σ := Tuple.sort b
  have h : Monotone (b ∘ σ) := Tuple.monotone_sort b
  refine ⟨f.trans σ.symm, ?_⟩
  intro i j he
  simpa only [Function.comp_apply,b,Equiv.trans_apply,Equiv.apply_symm_apply,
    Equiv.symm_apply_apply] using h he

variable {S} {e : ι ≃ Fin n} (h : S.Ordered e)

include h in
theorem Ordered.bounds (i : ι) :
    (S.below i).card ≤ (e i).val ∧ (e i).val + 1 ≤ (S.through i).card := by
  have ha : (S.below i).image e ⊆ Finset.Iio (e i) := by
    intro a ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_Iio.mpr (lt_of_not_ge fun he ↦
      (not_le.mpr ((S.mem_below _ _).mp hj)) (h _ _ he))
  have hb : Finset.Iic (e i) ⊆ (S.through i).image e := by
    intro a ha
    obtain ⟨j,rfl⟩ := e.surjective a
    exact Finset.mem_image.mpr ⟨j,(S.mem_through _ _).mpr (h _ _ (Finset.mem_Iic.mp ha)),rfl⟩
  have h₁ := Finset.card_le_card ha
  have h₂ := Finset.card_le_card hb
  rw [Finset.card_image_of_injective _ e.injective, Fin.card_Iio] at h₁
  rw [Finset.card_image_of_injective _ e.injective, Fin.card_Iic] at h₂
  exact ⟨h₁,h₂⟩

include h in
theorem Ordered.positions (i : ι) :
    (e i).val + (e (S.mate i)).val + 1 = (S.below i).card + (S.through i).card := by
  have hi := h.bounds i
  have hj := h.bounds (S.mate i)
  have hb : S.below (S.mate i) = S.below i := by simp only [below, mate_radius]
  have ht : S.through (S.mate i) = S.through i := by simp only [through, mate_radius]
  rw [hb,ht] at hj
  have := S.cardinality i
  have := S.tie_bounds i
  by_cases he : S.mate i = i
  · have := (S.singleton_iff i).mpr he
    rw [he]
    omega
  have hne : (e (S.mate i)).val ≠ (e i).val := fun h ↦ he (e.injective (Fin.ext h))
  omega

end ClassicalFPP.SectionEight.Sites
