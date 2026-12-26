import ClassicalFPP.SectionFiveSites
import ClassicalFPP.SectionFiveQuaternionicDeformationRows

/-! The prescribed retained-row changes are dominant in the original ambient rows. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace ClassicalFPP.SectionFive

/-- A first zero in a terminal row is the first ambient zero when every
ambient zero belongs to that terminal row. -/
theorem quaternionic_tail_first_zero {q s : ℕ} (β : Weight q) (hβ : Antitone β)
    (hs : s ≤ q) (hz : zeroLength β ≤ s) (R : Fin s)
    (hR : tailWeight β hs R = 0)
    (hfirst : ∀ j, j < R → tailWeight β hs j ≠ 0) :
    β (tailIndex hs R) = 0 ∧ ∀ j, j < tailIndex hs R → β j ≠ 0 := by
  refine ⟨hR, ?_⟩
  intro j hj hj0
  have htail := (zero_iff_tail hβ j).mp hj0
  have hjlt := j.isLt
  have hRlt := R.isLt
  have hjval : j.val < q - s + R.val := hj
  let k : Fin s := ⟨j.val - (q - s), by omega⟩
  have hk : tailIndex hs k = j := by
    apply Fin.ext
    dsimp [tailIndex, k]
    omega
  have hkr : k < R := by
    change j.val - (q - s) < R.val
    omega
  apply hfirst k hkr
  change β (tailIndex hs k) = 0
  rw [hk]
  exact hj0

/-- A last one in a terminal row is the last ambient one. -/
theorem quaternionic_tail_last_one {q s : ℕ} (β : Weight q) (hs : s ≤ q) (R : Fin s)
    (hR : tailWeight β hs R = 1)
    (hlast : ∀ j, R < j → tailWeight β hs j ≠ 1) :
    β (tailIndex hs R) = 1 ∧ ∀ j, tailIndex hs R < j → β j ≠ 1 := by
  refine ⟨hR, ?_⟩
  intro j hj hj1
  have hjlt := j.isLt
  have hRlt := R.isLt
  have hjval : q - s + R.val < j.val := hj
  let k : Fin s := ⟨j.val - (q - s), by omega⟩
  have hk : tailIndex hs k = j := by
    apply Fin.ext
    dsimp [tailIndex, k]
    omega
  have hrk : R < k := by
    change R.val < j.val - (q - s)
    omega
  apply hlast k hrk
  change β (tailIndex hs k) = 1
  rw [hk]
  exact hj1

/-- The canonical signed change in the retained small row gives an
admissible signed change of the original ambient row. -/
theorem quaternionic_tail_detecting_shift_admissible {q s : ℕ}
    (β : Weight q) (hβ : Antitone β) (hs : s ≤ q) (hz : zeroLength β ≤ s)
    (σ : Fin s ⊕ Fin s)
    (hc : (∃ R, σ = .inr R ∧ tailWeight β hs R = 1 ∧
        ∀ j, R < j → tailWeight β hs j ≠ 1) ∨
      (∃ R, σ = .inl R ∧ tailWeight β hs R = 0 ∧
        ∀ j, j < R → tailWeight β hs j ≠ 0)) :
    Antitone (minusculeShift β (Sum.map (tailIndex hs) (tailIndex hs) σ)) ∧
      ∀ j, 0 ≤ minusculeShift β (Sum.map (tailIndex hs) (tailIndex hs) σ) j := by
  rcases hc with ⟨R, rfl, hR, hlast⟩ | ⟨R, rfl, hR, hfirst⟩
  · obtain ⟨hR', hlast'⟩ := quaternionic_tail_last_one β hs R hR hlast
    exact quaternionic_lower_last_one_admissible β hβ (tailIndex hs R) hR' hlast'
  · obtain ⟨hR', hfirst'⟩ := quaternionic_tail_first_zero β hβ hs hz R hR hfirst
    exact quaternionic_raise_first_zero_admissible β hβ (tailIndex hs R) hR' hfirst'

/-- The first coordinate of the actual zero tail is the first ambient
zero, and raising that coordinate preserves ambient dominance. -/
theorem quaternionic_zero_tail_first_box_admissible {p : ℕ}
    (α : Weight p) (hα : Antitone α) (ha : 0 < zeroLength α) :
    let i := tailIndex (zeroLength_le α) (⟨0, ha⟩ : Fin (zeroLength α))
    α i = 0 ∧ (∀ j, j < i → α j ≠ 0) ∧
      Antitone (minusculeShift α (.inl i)) ∧ ∀ j, 0 ≤ minusculeShift α (.inl i) j := by
  intro i
  have hi : α i = 0 := (zero_iff_tail hα i).mpr (by dsimp [i, tailIndex]; omega)
  have hf : ∀ j, j < i → α j ≠ 0 := by
    intro j hj hj0
    have hz := (zero_iff_tail hα j).mp hj0
    change j.val < p - zeroLength α + 0 at hj
    omega
  exact ⟨hi, hf, quaternionic_raise_first_zero_admissible α hα i hi hf⟩

end ClassicalFPP.SectionFive
