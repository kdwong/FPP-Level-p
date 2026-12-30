import ClassicalFPP.SectionEightPairSums

/-! The positive root trace in a weakly decreasing nonnegative
diagonal grading of type D. -/
noncomputable section
open Module ClassicalFPP.SectionSix
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight

variable {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
  (e : Basis (Fin n) ℂ (Dual ℂ H)) (Y : H)
  {ι : Type*} [Fintype ι] (R : ι → Dual ℂ H)

local notation "D" => (pairs n).image (difference e)
local notation "S" => (pairs n).image (sumRoot e (fun _ _ ↦ 1))

theorem split_positive_image
    (hr : Set.range R = compactRowCoordinateRoots (Fin 0) e)
    (ho : Antitone fun i ↦ (e i Y).re) (hn : ∀ i, 0 ≤ (e i Y).re) :
    (Finset.univ.filter (fun α ↦ 0 < (R α Y).re)).image R =
      ((D) ∪ (S)).filter (fun v ↦ 0 < (v Y).re) := by
  ext v
  constructor
  · intro hv
    obtain ⟨α,hα,rfl⟩ := Finset.mem_image.mp hv
    have hp := (Finset.mem_filter.mp hα).2
    have h : R α ∈ Set.range R := ⟨α,rfl⟩
    rw [hr] at h
    refine Finset.mem_filter.mpr ⟨Finset.mem_union.mpr ?_,hp⟩
    rcases h.2 with ⟨⟨i⟩,_⟩|⟨i,j,hij,he|he|he⟩
    · exact Fin.elim0 i
    · rw [he,LinearMap.sub_apply,Complex.sub_re,sub_pos] at hp
      have hlt : i < j := lt_of_not_ge fun h ↦ hp.not_ge (ho h)
      exact Or.inl (Finset.mem_image.mpr ⟨(i,j),(mem_pairs _).mpr hlt,he.symm⟩)
    · right
      rcases hij.lt_or_gt with hlt|hlt
      · exact Finset.mem_image.mpr ⟨(i,j),(mem_pairs _).mpr hlt,by simp [sumRoot,he]⟩
      exact Finset.mem_image.mpr ⟨(j,i),(mem_pairs _).mpr hlt,by simp [sumRoot,he,add_comm]⟩
    rw [he,LinearMap.neg_apply,LinearMap.add_apply,Complex.neg_re,Complex.add_re] at hp
    linarith [hn i,hn j]
  intro hv
  obtain ⟨hv,hp⟩ := Finset.mem_filter.mp hv
  have h : v ∈ Set.range R := by
    rw [hr]
    rcases Finset.mem_union.mp hv with hv|hv
    · obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hv
      have hi : i < j := (mem_pairs _).mp hij
      exact ⟨sub_ne_zero.mpr (e.injective.ne hi.ne),.inr ⟨i,j,hi.ne,.inl rfl⟩⟩
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hv
    have hi : i < j := (mem_pairs _).mp hij
    simp only [sumRoot,Complex.ofReal_one,one_smul]
    exact ⟨basis_pair_sum_ne_zero e i j hi.ne,.inr ⟨i,j,hi.ne,.inr (.inl rfl)⟩⟩
  obtain ⟨α,rfl⟩ := h
  exact Finset.mem_image.mpr ⟨α,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,rfl⟩

/-- When the test element is constant on every tie and zero on the
zero block, the roots vanishing on the grading contribute zero. -/
theorem split_positive_sum
    (hr : Set.range R = compactRowCoordinateRoots (Fin 0) e) (hi : Function.Injective R)
    (ho : Antitone fun i ↦ (e i Y).re) (hn : ∀ i, 0 ≤ (e i Y).re)
    (T : H) (ht : ∀ i j, (e i Y).re = (e j Y).re → e i T = e j T)
    (hz : ∀ i, (e i Y).re = 0 → e i T = 0) :
    (∑ α ∈ Finset.univ.filter (fun α ↦ 0 < (R α Y).re), R α T) =
      ∑ i, 2 * ((n:ℂ) - 1 - i.val) * e i T := by
  have he : ∑ α ∈ Finset.univ.filter (fun α ↦ 0 < (R α Y).re), R α T =
      ∑ v ∈ ((D) ∪ (S)), v T := by
    rw [← Finset.sum_image (f := fun v : Dual ℂ H ↦ v T) hi.injOn,
      split_positive_image e Y R hr ho hn]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro v hv h
    have hp : (v Y).re ≤ 0 :=
      le_of_not_gt fun hpos ↦ h (Finset.mem_filter.mpr ⟨hv,hpos⟩)
    rcases Finset.mem_union.mp hv with hv|hv
    · obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hv
      have hij' : i < j := (mem_pairs _).mp hij
      simp only [difference,LinearMap.sub_apply,Complex.sub_re] at hp ⊢
      exact sub_eq_zero.mpr (ht i j (le_antisymm (sub_nonpos.mp hp) (ho hij'.le)))
    obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp hv
    simp only [sumRoot,Complex.ofReal_one,one_smul,LinearMap.add_apply,Complex.add_re] at hp ⊢
    rw [hz i (by linarith [hn i,hn j]),hz j (by linarith [hn i,hn j]),add_zero]
  have hc : ∀ i j : Fin n, i < j → (fun _ _ : Fin n ↦ (1:ℝ)) i j ≠ 0 :=
    fun _ _ _ ↦ one_ne_zero
  rw [he,Finset.sum_union (difference_disjoint_sumRoot e hc),
    Finset.sum_image (difference_inj e),Finset.sum_image (sumRoot_inj e hc),
    ← Finset.sum_add_distrib,pairs,Finset.sum_filter,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  have he' (j : Fin n) : difference e (i,j) T + sumRoot e (fun _ _ ↦ 1) (i,j) T =
      2 * e i T := by simp [difference,sumRoot]; ring
  have hu : Finset.univ.filter (fun j ↦ i < j) = Finset.Ioi i := by ext; simp
  simp only [he']
  rw [← Finset.sum_filter,hu,Finset.sum_const,Fin.card_Ioi,nsmul_eq_mul,
    Nat.cast_sub (by omega : i.val ≤ n - 1),Nat.cast_sub (show 1 ≤ n from Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt))]
  push_cast
  ring

end ClassicalFPP.SectionEight
