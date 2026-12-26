import ClassicalFPP.SectionSixObstruction
import ClassicalFPP.SectionFourAmbientBoundaryChoice
import ClassicalFPP.SectionFiveMinusculeRoots
import ClassicalFPP.UnitaryBlockData

/-! The strict row inequalities for a transferred directional weight. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SectionFive (minusculeShift)
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace ClassicalFPP.SectionSix

variable {a b ε δ n : ℕ} {α : Weight a} {β : Weight b} {i : Fin a}

def RaiseFree (α : Weight a) (i : Fin a) : Prop := ∀ j, j < i → α i < α j

theorem RaiseFree.admissible (h : RaiseFree α i) (hα : Antitone α) :
    Antitone (minusculeShift α (.inl i)) ∧ ∀ j, 0 ≤ minusculeShift α (.inl i) j := by
  constructor
  · intro j k hjk
    have := hα hjk
    simp only [minusculeShift, Sum.elim_inl]
    split_ifs <;> first | omega | subst k; have := h j (by omega); omega
  intro j
  simp only [minusculeShift, Sum.elim_inl]
  split_ifs <;> omega

theorem LowerFree.admissible (h : LowerFree α i) (hα : Antitone α) :
    Antitone (minusculeShift α (.inr i)) ∧ ∀ j, 0 ≤ minusculeShift α (.inr i) j := by
  constructor
  · intro j k hjk
    have := hα hjk
    simp only [minusculeShift, Sum.elim_inr]
    split_ifs <;> first | omega | subst j; have := h.2 k (by omega); omega
  intro j
  by_cases he : j = i
  · subst j
    have := h.1
    simp only [minusculeShift, Sum.elim_inr]
    omega
  simp [minusculeShift, he]

section Chain
variable (hα : Antitone α) (hβ : Antitone β)
  (f : Fin n ↪o Fin a) (w : Fin n → ℝ) (z : ℝ)
  (hs : ∀ i, (site α ε (f i) : ℝ) = w i + n - 1 - 2 * i.val + z)
  (hp : ∀ i, 0 < rowContent α β ε δ 0 (f i))
  (maximal : ∀ i k, 0 < rowContent α β ε δ 0 k →
    |rowContent α β ε δ 0 (f i) - rowContent α β ε δ 0 k| ≤ 1 → k ∈ Set.range f)

include hs in
private theorem no_tie {j k : Fin n} (adj : (f j).val + 1 = (f k).val)
    (he : α (f j) = α (f k)) (hw : w k < w j) : False := by
  have hjk : j < k := f.lt_iff_lt.mp (Fin.lt_def.mpr (by omega))
  have h₁ : (j.val : ℝ) + 1 ≤ k.val := by
    exact_mod_cast (show j.val + 1 ≤ k.val from hjk)
  have he' : (site α ε (f j) : ℝ) = site α ε (f k) + 2 := by
    exact_mod_cast (show site α ε (f j) = site α ε (f k) + 2 by
      unfold site
      have := (f k).isLt
      omega)
  linarith [hs j, hs k]

include hα hβ in
private theorem small_step {j k : Fin a} (adj : j.val + 1 = k.val) (he : α j = α k) :
    |rowContent α β ε δ 0 j - rowContent α β ε δ 0 k| ≤ 1 := by
  have hjk := rowContent_antitone hα hβ ε δ 0 (show j ≤ k by omega)
  rw [abs_of_nonneg (sub_nonneg.mpr hjk)]
  exact le_of_not_gt fun hg ↦ (rowContent_strict_boundary hα adj hg).ne he.symm

include hα hβ hs hp maximal in
theorem raise_free_in_chain (i : Fin n) (hr : UnitaryWeight.RaiseStrict w i) :
    RaiseFree α (f i) := by
  have ha : Antitone (fun j ↦ (α j : ℤ)) := fun _ _ h ↦ Int.ofNat_le.mpr (hα h)
  rcases SectionFour.raiseStrict_or_adjacent_equal _ ha (f i) with h | ⟨j, adj, he⟩
  · exact fun j hj ↦ Int.ofNat_lt.mp (h j hj)
  have ht : α j = α (f i) := Int.ofNat_inj.mp he
  have hj : j < f i := by omega
  have hjp := (hp i).trans_le (rowContent_antitone hα hβ ε δ 0 hj.le)
  obtain ⟨k, rfl⟩ := maximal i j hjp (by rw [abs_sub_comm]; exact small_step hα hβ adj ht)
  exact (no_tie f w z hs adj ht (hr k (f.lt_iff_lt.mp hj))).elim

include hα hβ hs hp maximal in
theorem lower_free_in_chain (i : Fin n) (hl : UnitaryWeight.LowerStrict w i)
    (ok : ¬ LowerObstruction α β ε δ (f i)) : LowerFree α (f i) := by
  have ha : Antitone (fun j ↦ (α j : ℤ)) := fun _ _ h ↦ Int.ofNat_le.mpr (hα h)
  rcases SectionFour.lowerStrict_or_adjacent_equal _ ha (f i) with h | ⟨j, adj, he⟩
  · exact lower_free_of_positive hα (hp i) (fun j hj _ ↦ Int.ofNat_lt.mp (h j hj)) ok
  have ht : α (f i) = α j := Int.ofNat_inj.mp he
  have hj : f i < j := by omega
  have hjp : 0 < rowContent α β ε δ 0 j :=
    (content_nonneg _ _ _).lt_of_ne fun eq ↦ ok ⟨hp i, Or.inr ⟨j, adj, ht, eq.symm⟩⟩
  obtain ⟨k, rfl⟩ := maximal i j hjp (small_step hα hβ adj ht)
  exact (no_tie f w z hs adj ht (hl k (f.lt_iff_lt.mp hj))).elim

end Chain
end ClassicalFPP.SectionSix
