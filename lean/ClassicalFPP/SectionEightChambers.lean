import ClassicalFPP.SectionEightPairSums

/-! Positive roots for any regular chamber compatible with the compact order. -/
noncomputable section
open Module ClassicalFPP.SectionSix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight

variable {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
  (e : Basis (Fin n) ℂ (Dual ℂ H)) (T : H)

def chamberSign (i j : Fin n) : ℝ :=
  if 0 < (e i T).re + (e j T).re then 1 else -1

theorem chamberSign_symm (i j : Fin n) : chamberSign e T i j = chamberSign e T j i := by
  unfold chamberSign
  rw [add_comm]

theorem chamberSign_ne (i j : Fin n) (_ : i < j) : chamberSign e T i j ≠ 0 := by
  unfold chamberSign
  split <;> norm_num

theorem oriented_sum_in_image {i j : Fin n} (h : i ≠ j) {v : Dual ℂ H}
    (hv : v = e i + e j ∨ v = -(e i + e j)) (hp : 0 < (v T).re) :
    v ∈ (pairs n).image (sumRoot e (chamberSign e T)) := by
  have he : sumRoot e (chamberSign e T) (i,j) = v := by
    rcases hv with rfl|rfl
    · simp only [LinearMap.add_apply,Complex.add_re] at hp
      simp [sumRoot,chamberSign,hp]
    · simp only [LinearMap.neg_apply,Complex.neg_re,LinearMap.add_apply,Complex.add_re,neg_pos] at hp
      simp only [sumRoot,chamberSign,if_neg hp.not_gt,Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul]
  rcases lt_or_gt_of_ne h with hij|hji
  · exact Finset.mem_image.mpr ⟨(i,j),(mem_pairs _).mpr hij,he⟩
  refine Finset.mem_image.mpr ⟨(j,i),(mem_pairs _).mpr hji,?_⟩
  rw [← he]
  simp only [sumRoot,chamberSign_symm e T j i,add_comm (e j)]

theorem positive_image {ι : Type*} [Fintype ι] (R : ι → Dual ℂ H)
    (hr : Set.range R = compactRowCoordinateRoots (Fin 0) e)
    (regular : ∀ α, (R α T).re ≠ 0) (ho : StrictAnti fun i ↦ (e i T).re) :
    (Finset.univ.filter (fun α ↦ 0 < (R α T).re)).image R =
      ((pairs n).image (difference e)) ∪ ((pairs n).image (sumRoot e (chamberSign e T))) := by
  ext v
  constructor
  · intro hv
    obtain ⟨α,hα,rfl⟩ := Finset.mem_image.mp hv
    have hp := (Finset.mem_filter.mp hα).2
    have h : R α ∈ Set.range R := ⟨α,rfl⟩
    rw [hr] at h
    apply Finset.mem_union.mpr
    rcases h.2 with ⟨⟨i⟩,_⟩|⟨i,j,hij,he|he⟩
    · exact Fin.elim0 i
    · rw [he,LinearMap.sub_apply,Complex.sub_re,sub_pos] at hp
      exact .inl (Finset.mem_image.mpr ⟨(i,j),(mem_pairs _).mpr (ho.lt_iff_gt.mp hp),he.symm⟩)
    exact .inr (oriented_sum_in_image e T hij he hp)
  have add_pos_root {v : Dual ℂ H} (h : v ∈ compactRowCoordinateRoots (Fin 0) e)
      (hp : 0 < (v T).re) : v ∈ (Finset.univ.filter (fun α ↦ 0 < (R α T).re)).image R := by
    rw [← hr] at h
    obtain ⟨α,rfl⟩ := h
    exact Finset.mem_image.mpr ⟨α,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,rfl⟩
  intro hv
  rcases Finset.mem_union.mp hv with h|h
  · obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp h
    have hi : i < j := (mem_pairs _).mp hij
    apply add_pos_root ⟨sub_ne_zero.mpr (e.injective.ne hi.ne),.inr ⟨i,j,hi.ne,.inl rfl⟩⟩
    exact sub_pos.mpr (ho hi)
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp h
  have hi : i < j := (mem_pairs _).mp hij
  have hn := basis_pair_sum_ne_zero e i j hi.ne
  have hr₁ : e i + e j ∈ compactRowCoordinateRoots (Fin 0) e :=
    ⟨hn,.inr ⟨i,j,hi.ne,.inr (.inl rfl)⟩⟩
  have hreg : (e i T).re + (e j T).re ≠ 0 := by
    obtain ⟨α,hα⟩ := show e i + e j ∈ Set.range R by rwa [hr]
    simpa only [hα,LinearMap.add_apply,Complex.add_re] using regular α
  rcases hreg.lt_or_gt with hp|hp
  · simp only [sumRoot,chamberSign,if_neg hp.not_gt,Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul]
    apply add_pos_root ⟨neg_ne_zero.mpr hn,.inr ⟨i,j,hi.ne,.inr (.inr rfl)⟩⟩
    simpa only [LinearMap.neg_apply,LinearMap.add_apply,Complex.neg_re,Complex.add_re,neg_pos] using hp
  simp only [sumRoot,chamberSign,if_pos hp,Complex.ofReal_one,one_smul]
  exact add_pos_root hr₁ hp

end ClassicalFPP.SectionEight
