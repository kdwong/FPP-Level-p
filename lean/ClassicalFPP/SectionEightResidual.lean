import ClassicalFPP.SectionEightInterval

/-! The original sites of the retained character and their folded contents. -/
noncomputable section
open scoped Classical
namespace ClassicalFPP.SectionEight.Retains
variable {ι : Type*} {S : Sites ι} {d : ℕ} {t : ℤ} (R : Retains S d t)

theorem inside (i : Fin d) : S.radius (R.index i) < 2 * (d : ℤ) := by
  have ht := R.bound
  have hi := i.isLt
  rw [Sites.radius, R.val_index, block, abs_lt]
  omega

theorem outside {k : ι} (hd : 0 < d) (hk : k ∉ Set.range R.index) :
    2 * (d : ℤ) + 2 + t ≤ S.val k ∨ S.val k ≤ -2 * (d : ℤ) - 2 + t := by
  by_contra h
  let i : Fin d :=
    ⟨min ((2 * (d : ℤ) + 1 + t - S.val k) / 4).toNat (d - 1), by omega⟩
  have he := S.spacing (show k ≠ R.index i from fun e ↦ hk ⟨i,e.symm⟩)
  rw [R.val_index, block] at he
  dsimp only [i] at he
  omega

theorem range_iff (k : ι) : k ∈ Set.range R.index ↔ S.radius k < 2 * (d : ℤ) := by
  constructor
  · rintro ⟨i,rfl⟩
    exact R.inside i
  intro h
  by_contra he
  have := S.radius_nonneg k
  have hh := R.outside (by omega) he
  have := R.bound
  rw [Sites.radius,abs_lt] at h
  omega

theorem outside_radius {k : ι} (hd : 0 < d) (hk : k ∉ Set.range R.index) :
    2 * (d : ℤ) < S.radius k := by
  have := R.outside hd hk
  have := R.bound
  rcases S.sign k with h|h <;> have := S.radius_nonneg k <;> omega

include R in
theorem interval_card (I : Finset ι) (l u : ℤ) (hl : 0 ≤ l) (hu : u < d)
    (hi : ∀ j : ι, ∀ m : ℤ, l ≤ m → m ≤ u →
      S.val j = 2 * (d : ℤ) - 2 + t - 4 * m → j ∈ I) :
    u + 1 - l ≤ (I.card : ℤ) := by
  let f (j : ι) := (2 * (d : ℤ) - 2 + t - S.val j) / 4
  have hs : Finset.Icc l u ⊆ I.image f := by
    intro m hm
    obtain ⟨hlm,hmu⟩ := Finset.mem_Icc.mp hm
    obtain ⟨j,hj⟩ := R.occurs m.toNat (by omega)
    unfold block at hj
    refine Finset.mem_image.mpr ⟨j,hi j m hlm hmu (by omega),?_⟩
    unfold f
    omega
  have h := (Finset.card_le_card hs).trans Finset.card_image_le
  rw [Int.card_Icc] at h
  omega

variable [Fintype ι]

theorem through_card (i : Fin d) :
    let p : ℤ := 2 * (d : ℤ) - 2 + t
    let z := S.radius (R.index i)
    (p + z) / 4 + 1 - (p - z + 3) / 4 ≤ ((S.through (R.index i)).card : ℤ) := by
  have ht := R.bound
  have hz := R.inside i
  dsimp only
  apply R.interval_card _ _ _ (by omega) (by omega)
  intro j m hl hu hj
  rw [Sites.mem_through]
  exact abs_le.mpr (by omega)

theorem below_card (i : Fin d) :
    let p : ℤ := 2 * (d : ℤ) - 2 + t
    let z := S.radius (R.index i)
    (p + z - 1) / 4 + 1 - (p - z + 4) / 4 ≤ ((S.below (R.index i)).card : ℤ) := by
  have ht := R.bound
  have hz := R.inside i
  dsimp only
  apply R.interval_card _ _ _ (by omega) (by omega)
  intro j m hl hu hj
  rw [Sites.mem_below]
  exact abs_lt.mpr (by omega)

/-- Every nonzero retained site has content exactly one half. -/
theorem content_half (i : Fin d) (hi : S.val (R.index i) ≠ 0) :
    S.content (R.index i) = 1 / 2 := by
  have h₀ := S.positive (R.index i) (abs_pos.mpr hi)
  have ht := R.bound
  have ha := R.through_card i
  have hb := R.below_card i
  have hc := R.val_index i
  have hs := S.sign (R.index i)
  dsimp only at ha hb
  unfold block at hc
  have h : S.twiceContent (R.index i) = 1 := by
    unfold Sites.twiceContent at *
    omega
  rw [Sites.content,h,Int.cast_one]

end ClassicalFPP.SectionEight.Retains
