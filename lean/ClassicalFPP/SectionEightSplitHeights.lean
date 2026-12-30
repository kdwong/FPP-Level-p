import ClassicalFPP.SectionEightSplitRootSum

/-! The modular trace on each of the two-dimensional split planes. -/
noncomputable section
open Module ClassicalFPP.SectionSix
open scoped Classical
namespace ClassicalFPP.SectionEight
set_option autoImplicit false
set_option maxHeartbeats 795000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {d r δ : ℕ}

def planeFirst (hd : d = 2*r + δ) (j : Fin r) : Fin d := ⟨2*j.val,by omega⟩
def planeSecond (hd : d = 2*r + δ) (j : Fin r) : Fin d := ⟨2*j.val+1,by omega⟩

theorem planeFirst_ne_planeSecond (hd : d = 2*r + δ) (j : Fin r) : planeFirst hd j ≠ planeSecond hd j :=
  fun he ↦ (show 2*j.val ≠ 2*j.val+1 by omega) (congrArg Fin.val he)

/-- The split grading has equal entries on consecutive pairs and one
zero at the end if $d$ is odd. -/
def splitHeight (r : ℕ) (i : Fin d) : ℝ := (r : ℝ) - (i.val / 2 : ℕ)

theorem splitHeight_antitone (r d : ℕ) : Antitone (splitHeight (d := d) r) := by
  intro i j hij
  apply sub_le_sub_left
  exact_mod_cast Nat.div_le_div_right (show i.val ≤ j.val from hij)

theorem splitHeight_nonneg (hd : d = 2*r + δ) (hδ : δ ≤ 1) (i : Fin d) :
    0 ≤ splitHeight r i := by
  apply sub_nonneg.mpr
  exact_mod_cast (show i.val / 2 ≤ r by omega)

theorem splitHeight_eq (r : ℕ) (i j : Fin d) :
    splitHeight r i = splitHeight r j ↔ i.val / 2 = j.val / 2 := by
  simp [splitHeight]

theorem on_plane_iff (hd : d = 2*r + δ) (j : Fin r) (i : Fin d) :
    i.val / 2 = j.val ↔ i = planeFirst hd j ∨ i = planeSecond hd j := by
  simp only [Fin.ext_iff,planeFirst,planeSecond]
  omega

/-- The modular coefficient $4(r-1-j)+1+2δ$ is half the sum of
positive roots on the $j$-th split generator, with indices starting at zero. -/
theorem plane_root_sum {H : Type*} [AddCommGroup H] [Module ℂ H]
    (e : Basis (Fin d) ℂ (Dual ℂ H)) (Y : H) {ι : Type*} [Fintype ι]
    (R : ι → Dual ℂ H)
    (hr : Set.range R = compactRowCoordinateRoots (Fin 0) e) (hi : Function.Injective R)
    (hd : d = 2*r + δ) (hδ : δ ≤ 1)
    (hy : ∀ i, (e i Y).re = splitHeight r i)
    (T : H) (j : Fin r)
    (ht : ∀ i, e i T = (if i = planeFirst hd j then 1 else 0) + (if i = planeSecond hd j then 1 else 0)) :
    (∑ α ∈ Finset.univ.filter (fun α ↦ 0 < (R α Y).re), R α T) =
      4 * (2 * ((r:ℂ) - 1 - j.val) + 1/2 + δ) := by
  have ho : Antitone fun i ↦ (e i Y).re := by
    simp_rw [hy]
    exact splitHeight_antitone r d
  have hn : ∀ i, 0 ≤ (e i Y).re := fun i ↦ (hy i).symm ▸ splitHeight_nonneg hd hδ i
  have hv (i : Fin d) : e i T = if i.val / 2 = j.val then 1 else 0 := by
    simp only [ht,on_plane_iff hd j i]
    by_cases he : i = planeFirst hd j
    · subst i
      simp [planeFirst_ne_planeSecond hd j]
    simp [he]
  have htie (i k : Fin d) (h : (e i Y).re = (e k Y).re) : e i T = e k T := by
    rw [hy,hy,splitHeight_eq] at h
    rw [hv,hv,h]
  have hz (i : Fin d) (h : (e i Y).re = 0) : e i T = 0 := by
    rw [hy,splitHeight,sub_eq_zero] at h
    have ha : r = i.val / 2 := by exact_mod_cast h
    rw [hv,if_neg (by omega)]
  rw [split_positive_sum e Y R hr hi ho hn T htie hz]
  simp only [ht,mul_add,mul_ite,mul_one,mul_zero,Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]
  have hc : (d:ℂ) = 2 * (r:ℂ) + δ := by exact_mod_cast hd
  simp only [planeFirst,planeSecond,hc]
  push_cast
  ring

end ClassicalFPP.SectionEight
