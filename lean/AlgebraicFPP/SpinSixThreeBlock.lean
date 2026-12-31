import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The maximal grading block for the signed orbit of (10/3,3/2,0,0). -/
noncomputable section
open scoped BigOperators
set_option autoImplicit false

namespace ClassicalFPP.SectionSix.SixThree

/-- The weakly good inequalities for the short roots and the two signs
of each cross root exclude the required half-integral central value. -/
theorem maximal_block {ι : Type} (v : ι → ℝ) (i j : ι)
    (hi : |v i| = 10/3) (hj : |v j| = 3/2) (hz : ∀ a, a ≠ i → a ≠ j → v a = 0)
    (S : Finset ι) (hs : S.Nonempty) (hpos : ∀ a ∈ S, 0 ≤ v a)
    (hcross : ∀ a ∈ S, ∀ k ∉ S, |v k| ≤ v a) :
    ¬ ∃ m : ℤ, 2 * ∑ a ∈ S, v a = (m : ℝ) := by
  classical
  have hmem : i ∈ S := by
    by_contra hn
    obtain ⟨a,ha⟩ := hs
    have h := hcross a ha i hn
    rw [hi,← abs_of_nonneg (hpos a ha)] at h
    by_cases e : a = j
    · rw [e,hj] at h
      norm_num at h
    rw [hz a (fun he ↦ hn (he ▸ ha)) e,abs_zero] at h
    norm_num at h
  have hne : j ≠ i := by
    intro e
    rw [e,hi] at hj
    norm_num at hj
  have htop := (abs_of_nonneg (hpos i hmem)).symm.trans hi
  rintro ⟨m,he⟩
  rw [← Finset.add_sum_erase S v hmem,htop] at he
  by_cases h : j ∈ S
  · have hj' := (abs_of_nonneg (hpos j h)).symm.trans hj
    have hmem' := Finset.mem_erase.mpr ⟨hne,h⟩
    have hu : ∑ a ∈ (S.erase i).erase j, v a = 0 :=
      Finset.sum_eq_zero fun a ha ↦ hz a
        (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1 (Finset.mem_erase.mp ha).1
    rw [← Finset.add_sum_erase (S.erase i) v hmem', hj', hu] at he
    have hlo : (9 : ℝ) < m := by linarith
    have hhi : (m : ℝ) < 10 := by linarith
    have : (9 : ℤ) < m := by exact_mod_cast hlo
    have : m < 10 := by exact_mod_cast hhi
    omega
  · have hu : ∑ a ∈ S.erase i, v a = 0 :=
      Finset.sum_eq_zero fun a ha ↦ hz a (Finset.mem_erase.mp ha).1
        (fun e ↦ h (e ▸ (Finset.mem_erase.mp ha).2))
    rw [hu] at he
    have hlo : (6 : ℝ) < m := by linarith
    have hhi : (m : ℝ) < 7 := by linarith
    have : (6 : ℤ) < m := by exact_mod_cast hlo
    have : m < 7 := by exact_mod_cast hhi
    omega

#print axioms maximal_block

end ClassicalFPP.SectionSix.SixThree
