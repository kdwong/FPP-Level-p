import ClassicalFPP.SectionSevenSites
import ClassicalFPP.SectionSixRowDirection

/-! The exceptional upper boundary of the retained even row. -/

noncomputable section
open ClassicalFPP.SectionSix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace ClassicalFPP.SectionSeven

variable {p q : ℕ} {α : Weight p} {β : Weight q}
namespace Cut
variable (C : Cut α β)
include C

theorem first_exterior {B : ℕ} (hB : B ∈ exteriorSites β α 1 0)
    (hmin : ∀ X ∈ exteriorSites β α 1 0, B ≤ X) :
    content (diagram α β) 0 B =
      (multiplicity α β : ℝ) + 1 + (B - (2 * (zeroLength β : ℝ) + 1)) -
        (((exteriorSites β α 1 0).count B - 1 : ℕ) : ℝ) / 2 := by
  have h := first_exterior_rawContent C.odd C.even C.dim hB hmin
  have hpos := first_exterior_positive C.odd C.even C.dim hB hmin
  simp only [Nat.cast_one, Nat.cast_zero, add_zero] at h hpos
  rw [show 2 * zeroLength β + 1 - 2 * retainedRank α (zeroLength β) 1 0 =
      2 * multiplicity α β + 1 from C.residual.2] at h
  have ht := rawContent_twist (diagram α β) (1 / 2) (1 / 2) B
  rw [sub_self] at ht
  rw [content, ht, diagram, max_eq_right (add_nonneg hpos.le (by norm_num : (0 : ℝ) ≤ 1 / 2)), h]
  push_cast
  ring

/-- If the cutoff site itself is present, the next retained site is at
least two steps below it, and all the degrees satisfy the sharper bound. -/
theorem at_cut (hcut : 2 * zeroLength β + 1 ∈ exteriorSites β α 1 0) :
    (diagram α β).count (2 * zeroLength β + 1) = 1 ∧
    content (diagram α β) 0 (2 * zeroLength β + 1) = (multiplicity α β : ℝ) + 1 ∧
    (∀ X ∈ retainedSites β α 1 0, X + 2 ≤ 2 * zeroLength β + 1) ∧
    (∀ i, C.degree i ≤ 2 * multiplicity α β + 2) := by
  obtain ⟨hs, _, hl⟩ := exterior_at_cut_sites C.odd C.even C.dim hcut
  refine ⟨hs, ?_, hl, ?_⟩
  · have hz : (exteriorSites β α 1 0).count (2 * zeroLength β + 1) = 1 :=
      ((Multiset.count_le_of_le _ (Multiset.filter_le _ _)).trans_eq hs).antisymm
        (Multiset.one_le_count_iff_mem.mpr hcut)
    rw [C.first_exterior hcut (fun X hx ↦ le_of_not_gt (Multiset.mem_filter.mp hx).2), hz]
    simp
  intro i
  let k : Fin (rank α β) := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  have hk : site α 0 (tailIndex C.size k) ∈ retainedSites β α 1 0 := by
    apply Multiset.mem_filter.mpr
    exact ⟨by rw [sites_swap]; exact site_mem_sites α β _, C.retained k⟩
  have ht := hl _ hk
  apply le_trans (C.ordered (show k ≤ i from Fin.le_def.mpr (Nat.zero_le _)))
  have := C.size
  have := C.fit
  have := i.isLt
  simp only [site, tailIndex, SectionFive.tailIndex, k] at ht
  simp only [degree, multiplicity, tailIndex, SectionFive.tailIndex, k]
  omega

/-- The lower bound m+3/2 holds throughout the exterior if the cutoff
site is absent. In its presence m+1 is the sharp uniform lower bound. -/
theorem exterior_bound {B : ℕ} (hB : B ∈ exteriorSites β α 1 0) :
    (multiplicity α β : ℝ) + 1 ≤ content (diagram α β) 0 B ∧
    (2 * zeroLength β + 1 ∉ exteriorSites β α 1 0 →
      (multiplicity α β : ℝ) + 3 / 2 ≤ content (diagram α β) 0 B) := by
  let E := exteriorSites β α 1 0
  let Y := E.toFinset.min' ⟨B, Multiset.mem_toFinset.mpr hB⟩
  have hY : Y ∈ E := Multiset.mem_toFinset.mp (Finset.min'_mem _ _)
  have hmin (X) (hX : X ∈ E) : Y ≤ X := Finset.min'_le _ _ (Multiset.mem_toFinset.mpr hX)
  have le : content (diagram α β) 0 Y ≤ content (diagram α β) 0 B :=
    content_monotone_on_sites C.odd C.even _ (Multiset.mem_filter.mp hY).1
      (Multiset.mem_filter.mp hB).1 (hmin _ hB)
  by_cases eq : Y = 2 * zeroLength β + 1
  · rw [eq] at hY le
    exact ⟨(C.at_cut hY).2.1.symm.trans_le le, fun h ↦ (h hY).elim⟩
  have ht : 2 * zeroLength β + 1 < Y :=
    lt_of_le_of_ne (le_of_not_gt (Multiset.mem_filter.mp hY).2) (Ne.symm eq)
  have ht' : 2 * (zeroLength β : ℝ) + 1 + 1 ≤ Y := by exact_mod_cast ht
  have hc : (((exteriorSites β α 1 0).count Y - 1 : ℕ) : ℝ) ≤ 1 := by
    have := exterior_count_le_two (B := Y) (ε := 1) (δ := 0) C.odd C.even
    exact_mod_cast (show (exteriorSites β α 1 0).count Y - 1 ≤ 1 by omega)
  rw [C.first_exterior hY hmin] at le
  exact ⟨by linarith, fun _ ↦ by linarith⟩

/-- There are precisely two possible values for an obstructed first
occurrence. The obstruction is at the first retained position. -/
theorem obstruction {j : Fin (rank α β)}
    (first : ∀ i, i < j → C.degree j < C.degree i)
    (blocked : ¬ RaiseFree α (tailIndex C.size j)) :
    j.val = 0 ∧
    ((site α 0 (tailIndex C.size j) = 2 * zeroLength β - 1 ∧
      C.degree j = 2 * multiplicity α β + 2) ∨
     (site α 0 (tailIndex C.size j) = 2 * zeroLength β ∧
      C.degree j = 2 * multiplicity α β + 3)) := by
  unfold RaiseFree at blocked
  push Not at blocked
  obtain ⟨a, ha, he⟩ := blocked
  have eq := (C.even ha.le).antisymm he
  have ha' : a.val < p - rank α β + j.val := ha
  have hsize := C.size
  have hfit := C.fit
  have hj : j.val = 0 := by
    by_contra h
    let k : Fin (rank α β) := ⟨0, by omega⟩
    have hc := first k (Fin.lt_def.mpr (show 0 < j.val by omega))
    have hka : a ≤ tailIndex C.size k := by
      by_contra! hka
      let i : Fin (rank α β) := ⟨a.val - (p - rank α β), by omega⟩
      have hle : p - rank α β + 0 < a.val := hka
      have hi : i < j := Fin.lt_def.mpr (by dsimp [i]; omega)
      have hi' : tailIndex C.size i = a := Fin.ext (by
        change p - rank α β + (a.val - (p - rank α β)) = a.val; omega)
      have hbad := first i hi
      rw [degree, degree, hi', eq] at hbad
      omega
    have hle := C.even hka
    rw [degree, degree] at hc
    omega
  have hj' : (tailIndex C.size j).val = p - rank α β := by
    change p - rank α β + j.val = _; omega
  let i : Fin p := ⟨p - rank α β - 1, by omega⟩
  have heq : α i = α (tailIndex C.size j) :=
    ((C.even (show a ≤ i from Fin.le_def.mpr (by dsimp [i]; omega))).trans he).antisymm
      (C.even (show i ≤ tailIndex C.size j from Fin.le_def.mpr (by dsimp [i]; omega)))
  have hhi := C.retained j
  have hlo : ¬ site α 0 i ≤ 2 * zeroLength β :=
    mt (C.index_iff i).mp (by dsimp [i]; omega)
  rw [site, heq] at hlo
  have hi : i.val = p - rank α β - 1 := rfl
  have := j.isLt
  simp only [site, degree, multiplicity] at hhi ⊢
  omega

end Cut
end ClassicalFPP.SectionSeven
