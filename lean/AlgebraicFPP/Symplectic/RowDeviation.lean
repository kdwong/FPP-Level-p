import AlgebraicFPP.Symplectic.RowEndpoints

/-! Compact weights on a fine Levi factor of Sp(p,q). -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP.SectionFive
namespace Rows

variable {p q : ℕ} {α : Weight p} {β : Weight q}

open SymplecticSum

/-- The difference of the twice shifted weight of the first row
and twice the centre of the block. -/
def deviation (α : Weight p) (β : Weight q) (x : ℝ) (b : ℕ) : ℝ :=
  phase α b - phase β b + 2 * (lower (atRow α β) x : ℝ) -
    2 * (lower (atRow β α) x : ℝ) +
    (equal (atRow α β) x : ℝ) - (equal (atRow β α) x : ℝ)

theorem deviation_swap (α : Weight p) (β : Weight q) (x : ℝ) (b : ℕ) :
    deviation β α x b = -deviation α β x b := by unfold deviation; ring

theorem deviation_eq (hα : Antitone α) (hβ : Antitone β) {b d : ℕ}
    (hb : b ∈ sites α β) (hd : d ∈ sites α β)
    (h : content (sites α β) b = content (sites α β) d) (x : ℝ) :
    deviation α β x b = deviation α β x d := by
  have h₁ := phase_eq hα hβ hb hd h
  rw [← swap α β] at hb hd h
  have h₂ := phase_eq hβ hα hb hd h
  rw [deviation,deviation,h₁,h₂]

private theorem comparison {r s a b c d : ℕ} {D : ℝ}
    (hf : D = (r : ℝ) - s + b - a) (hg : D = (s : ℝ) - r + c - d)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1) (h : r ≠ s) :
    D = 0 := by
  rcases h.lt_or_gt with hr | hr
  · have he : (r : ℝ) + 1 ≤ s := by exact_mod_cast (show r+1 ≤ s by omega)
    have h₁ : (b : ℝ) ≤ 1 := by exact_mod_cast hb
    have h₂ : (d : ℝ) ≤ 1 := by exact_mod_cast hd
    linarith only [hf,hg,he,h₁,h₂,Nat.cast_nonneg (α := ℝ) a,Nat.cast_nonneg (α := ℝ) c]
  · have he : (s : ℝ) + 1 ≤ r := by exact_mod_cast (show s+1 ≤ r by omega)
    have h₁ : (a : ℝ) ≤ 1 := by exact_mod_cast ha
    have h₂ : (c : ℝ) ≤ 1 := by exact_mod_cast hc
    linarith only [hf,hg,he,h₁,h₂,Nat.cast_nonneg (α := ℝ) b,Nat.cast_nonneg (α := ℝ) d]

/-- For unequal row multiplicities the compact character is scalar
on the entire block. -/
theorem deviation_zero (hα : Antitone α) (hβ : Antitone β) {b : ℕ} (hb : b ∈ sites α β)
    {x : ℝ} (hx : content (sites α β) b = x)
    (hne : equal (atRow α β) x ≠ equal (atRow β α) x) :
    deviation α β x b = 0 := by
  obtain ⟨l,u,hi⟩ := interval hb
  rw [hx] at hi
  have hj := hi
  rw [← swap α β] at hj
  refine comparison (a := (rowSites α).count l) (b := (rowSites β).count l)
    (c := (rowSites α).count u) (d := (rowSites β).count u) ?_ ?_
    (row_count_le_one hα l) (row_count_le_one hβ l) (row_count_le_one hα u)
    (row_count_le_one hβ u) hne
  · rw [deviation_eq hα hβ hb hi.left (hx.trans hi.left_value.symm),deviation,
      phase,phase,below_first hα hβ hi,below_first hβ hα hj]
    ring
  · have h₁ := congrArg (Nat.cast : ℕ → ℝ) (through_last hα hβ hi)
    have h₂ := congrArg (Nat.cast : ℕ → ℝ) (through_last hβ hα hj)
    simp only [Nat.cast_add] at h₁ h₂
    rw [deviation_eq hα hβ hb hi.right (hx.trans hi.right_value.symm),deviation,phase,phase]
    linarith only [h₁,h₂]

/-- Compact highest weight after subtracting the noncompact radical trace. -/
def shifted (α : Weight p) (β : Weight q) (i : Fin p) : ℝ :=
  (α i : ℝ) - (2 * (lower (atRow β α) (atRow α β i) : ℝ) +
    equal (atRow β α) (atRow α β i))

/-- Centre after subtracting half the full radical trace. -/
def centre (α : Weight p) (β : Weight q) (x : ℝ) : ℝ :=
  x - (2 * ((lower (atRow α β) x : ℝ) + lower (atRow β α) x) +
    ((equal (atRow α β) x : ℝ) + equal (atRow β α) x) + 1) / 2

theorem centre_swap (α : Weight p) (β : Weight q) (x : ℝ) :
    centre β α x = centre α β x := by unfold centre; ring

theorem shifted_eq (hα : Antitone α) (β : Weight q) (i : Fin p) :
    2 * (shifted α β i - centre α β (atRow α β i)) =
      deviation α β (atRow α β i) (site α i) := by
  have h := phase_add (mem_pair α β i)
  change phase α (site α i) + phase β (site α i) = 2 * atRow α β i + 1 at h
  unfold deviation shifted centre
  linarith only [phase_site hα i,h]

theorem shifted_same (hα : Antitone α) (hβ : Antitone β) {i j : Fin p}
    (h : atRow α β i = atRow α β j) : shifted α β i = shifted α β j := by
  have he := shifted_eq hα β i
  rw [h,deviation_eq hα hβ (mem_pair α β i) (mem_pair α β j) h] at he
  linarith only [he,shifted_eq hα β j]

theorem shifted_opposite (hα : Antitone α) (hβ : Antitone β) {i : Fin p} {j : Fin q}
    (h : atRow α β i = atRow β α j) :
    shifted α β i + shifted β α j = 2 * centre α β (atRow α β i) := by
  have hb := mem_pair β α j
  have hc : content (sites α β) (site α i) = content (sites α β) (site β j) := by
    simpa only [atRow,swap α β] using h
  rw [swap α β] at hb
  have he := shifted_eq hβ α j
  rw [← h,centre_swap α β,deviation_swap α β,← deviation_eq hα hβ (mem_pair α β i) hb hc] at he
  linarith only [he,shifted_eq hα β i]

theorem shifted_central (hα : Antitone α) (hβ : Antitone β) (i : Fin p)
    (hne : equal (atRow α β) (atRow α β i) ≠ equal (atRow β α) (atRow α β i)) :
    shifted α β i = centre α β (atRow α β i) := by
  have he := shifted_eq hα β i
  rw [deviation_zero (x := atRow α β i) hα hβ (mem_pair α β i) rfl hne] at he
  linarith only [he]

end Rows
end ClassicalFPP.SectionFive
