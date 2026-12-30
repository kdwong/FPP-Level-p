import ClassicalFPP.SectionEightInterval

/-! The two entries of the residual exterior-square weight and the compact boundary. -/
noncomputable section
open scoped Classical
namespace ClassicalFPP.SectionEight

variable {ι : Type*} {S : Sites ι} {d n : ℕ} {t ε : ℤ}

/-- The first two positions for the positive direction, the last two for
the negative direction, expressed in terms of the signed sites. -/
def edge (S : Sites ι) (d : ℕ) (t ε : ℤ) (i : ι) : Prop :=
  S.val i = ε * (2 * (d : ℤ) - 2) + t ∨ S.val i = ε * (2 * (d : ℤ) - 6) + t

def increment (S : Sites ι) (d : ℕ) (t ε : ℤ) (i : ι) : ℤ :=
  if edge S d t ε i then 2 * ε else 0

theorem edge_iff_pair (R : Retains S d t) (hd : 2 ≤ d) (hε : ε = 1 ∨ ε = -1) :
    ∃ i j : Fin d, i ≠ j ∧ ∀ k,
      edge S d t ε k ↔ k = R.index i ∨ k = R.index j := by
  have H (i j : Fin d)
      (hi : block d t i.val = ε * (2 * (d : ℤ) - 2) + t)
      (hj : block d t j.val = ε * (2 * (d : ℤ) - 6) + t) :
      ∀ k, edge S d t ε k ↔ k = R.index i ∨ k = R.index j := by
    intro k
    rw [edge, ← hi, ← hj, ← R.val_index, ← R.val_index,
      S.injective.eq_iff, S.injective.eq_iff]
  rcases hε with rfl|rfl
  · refine ⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp,H _ _ ?_ ?_⟩ <;>
      simp only [block] <;> omega
  refine ⟨⟨d-1,by omega⟩,⟨d-2,by omega⟩,by simp; omega,H _ _ ?_ ?_⟩ <;>
    simp only [block] <;> omega

theorem edge_spacing (hε : ε = 1 ∨ ε = -1)
    (hb : ∀ i, S.val i ≠ ε * (2 * (d : ℤ) + 2) + t)
    {i j : ι} (h : S.val j + 4 ≤ S.val i) :
    S.val j + increment S d t ε j + 4 ≤ S.val i + increment S d t ε i := by
  have hp := S.parity i j
  have hi := hb i
  have hj := hb j
  unfold increment edge
  rcases hε with rfl|rfl <;> split_ifs <;> omega

theorem edge_dominant {m : Fin n → ℤ} (hm : Antitone m)
    (hp : ∀ i j, m i % 2 = m j % 2)
    (hε : ε = 1 ∨ ε = -1)
    (hb : ∀ i, (Sites.ofWeight m hm hp).val i ≠ ε * (2 * (d : ℤ) + 2) + t) :
    Antitone fun i ↦ m i + increment (Sites.ofWeight m hm hp) d t ε i := by
  cases n with
  | zero => exact fun i ↦ Fin.elim0 i
  | succ n =>
    apply Fin.antitone_iff_succ_le.mpr
    intro i
    have a := hm (Fin.castSucc_le_succ i)
    have h := edge_spacing (d := d) (t := t) hε hb (i := i.castSucc) (j := i.succ) (by
      simp only [Sites.ofWeight,Fin.val_succ,Fin.val_castSucc]
      omega)
    change m i.succ + _ ≤ m i.castSucc + _
    simp only [Sites.ofWeight, Fin.val_succ, Fin.val_castSucc] at h ⊢
    omega

/-- In the direction supplied by the longest interval, addition of the
exterior weight preserves dominance of the original compact weight. -/
theorem Longest.dominant {m : Fin n → ℤ} {hm : Antitone m}
    {hp : ∀ i j, m i % 2 = m j % 2}
    (L : Longest (Sites.ofWeight m hm hp) d t) (hd : 2 ≤ d) :
    ∃ (ε : ℤ) (i j : Fin d), (ε = 1 ∨ ε = -1) ∧ ε * t ≤ 0 ∧ i ≠ j ∧
      Antitone fun k ↦ m k + if k = L.index i ∨ k = L.index j then 2 * ε else 0 := by
  obtain ⟨ε,hε,ht,hb⟩ := L.direction
  obtain ⟨i,j,hij,he⟩ := edge_iff_pair L.toRetains hd hε
  refine ⟨ε,i,j,hε,ht,hij,?_⟩
  simpa only [increment,he] using edge_dominant hm hp hε hb

end ClassicalFPP.SectionEight
