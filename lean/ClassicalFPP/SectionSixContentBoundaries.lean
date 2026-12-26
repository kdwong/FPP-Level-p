import ClassicalFPP.SectionSixBlocks
import ClassicalFPP.SectionSixLattice

/-! Compact boundaries on the two orthogonal lattices. -/

noncomputable section
open scoped Classical
set_option autoImplicit false

namespace ClassicalFPP.SectionSix

variable {p q ε δ : ℕ} {α : Weight p} {β : Weight q}

/-- The first row of the chamber projection, with common translation t.
The second row is obtained by interchanging the two signatures. -/
def rowContent (α : Weight p) (β : Weight q) (ε δ : ℕ) (t : ℝ) (i : Fin p) : ℝ :=
  content (sites α β ε δ) (((ε : ℝ) + δ) / 2 - t) (site α ε i)

theorem sites_swap (α : Weight p) (β : Weight q) (ε δ : ℕ) :
    sites β α δ ε = sites α β ε δ := add_comm _ _

theorem rowContent_swap (α : Weight p) (β : Weight q) (ε δ : ℕ) (t : ℝ) (j : Fin q) :
    rowContent β α δ ε t j =
      content (sites α β ε δ) (((ε : ℝ) + δ) / 2 - t) (site β δ j) := by
  rw [rowContent, sites_swap α β, add_comm (δ : ℝ)]

theorem rowContent_antitone (hα : Antitone α) (hβ : Antitone β) (ε δ : ℕ) (t : ℝ) :
    Antitone (rowContent α β ε δ t) := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | hij
  · exact le_rfl
  exact content_monotone_on_sites hα hβ _ (site_mem_sites α β j) (site_mem_sites α β i)
    ((Nat.le_add_right _ 2).trans (site_spacing hα hij))

/-- The index formulation also applies at the two ends of a row of
arbitrary rank. The sign of the last even entry is chosen nonnegative. -/
theorem rowContent_strict_boundary (hα : Antitone α) {t : ℝ} {i j : Fin p}
    (hij : i.val + 1 = j.val)
    (hg : 1 < rowContent α β ε δ t i - rowContent α β ε δ t j) :
    α j < α i := by
  have hij' : i < j := Fin.lt_def.mpr (by omega)
  refine (hα hij'.le).lt_of_ne fun he ↦ ?_
  have hs : site α ε i = site α ε j + 2 := by
    have := j.isLt
    dsimp [site]
    omega
  have h := content_row_gap (sites α β ε δ) (((ε : ℝ) + δ) / 2 - t)
    (site_mem_sites α β i) (site_mem_sites α β j) (by omega)
  have hs' : (site α ε i : ℝ) = site α ε j + 2 := by exact_mod_cast hs
  unfold rowContent at hg
  linarith

/-- At a zero interface in mixed parity the only possibly obstructed
positive content is one half. -/
theorem rowContent_mixed_interface (hα : Antitone α) (hm : ε + δ = 1)
    {i j : Fin p} (hij : i.val + 1 = j.val)
    (hg : 1 / 2 < rowContent α β ε δ 0 i) (hz : rowContent α β ε δ 0 j = 0) :
    α j < α i := by
  refine (hα (Fin.le_def.mpr (by omega) : i ≤ j)).lt_of_ne fun he ↦ ?_
  have hs : site α ε i = site α ε j + 2 := by
    have := j.isLt
    dsimp [site]
    omega
  have hκ : (ε : ℝ) + δ = 1 := by exact_mod_cast hm
  simp only [rowContent, hκ, sub_zero, content] at hg hz
  have hlow := (le_max_right _ _).trans hz.le
  have h := mixed_zero_interface (sites α β ε δ)
    (site_mem_sites α β i) (site_mem_sites α β j) hs hlow
  exact hg.not_ge (max_le (by norm_num) h)

/-- The common unitary translation, with the same lattice origin on both
sides. On a positive interval the truncation is immaterial. -/
theorem unitary_positive_content (α : Weight p) (β : Weight q) (ε δ : ℕ)
    (t : ℝ) (B : ℕ) (hp : 0 < content (sites α β ε δ) (((ε : ℝ) + δ) / 2 - t) B) :
    unitaryRawContent (sites α β ε δ) B + t =
      content (sites α β ε δ) (((ε : ℝ) + δ) / 2 - t) B +
        ((p : ℝ) + q - 1 + ε + δ) / 2 := by
  have h := (lt_max_iff.mp hp).resolve_left (lt_irrefl _)
  rw [content, max_eq_right h.le, rawContent_twist, unitary_rawContent_shift]
  ring

/-- For a positive content all coordinates of the same content are
retained together under the unitary change of origin. -/
theorem unitary_positive_interval_iff (α : Weight p) (β : Weight q) (ε δ : ℕ)
    (t a b : ℝ) (ha : 0 < a) (B : ℕ) :
    let C := ((p : ℝ) + q - 1 + ε + δ) / 2
    content (sites α β ε δ) (((ε : ℝ) + δ) / 2 - t) B ∈ Set.Icc a b ↔
      unitaryRawContent (sites α β ε δ) B + t ∈ Set.Icc (a + C) (b + C) := by
  dsimp only [Set.mem_Icc, content]
  rw [unitary_rawContent_shift, rawContent_twist]
  constructor
  · rintro ⟨hl, hu⟩
    have := (le_max_iff.mp hl).resolve_left ha.not_ge
    exact ⟨by linarith, by linarith [(le_max_right _ _).trans hu]⟩
  · rintro ⟨hl, hu⟩
    exact ⟨le_max_of_le_right (by linarith), max_le (by linarith) (by linarith)⟩

end ClassicalFPP.SectionSix
