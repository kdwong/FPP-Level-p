import ClassicalFPP.SectionFiveSiteDecomposition

/-! The retained content formulas on the original compact weight. -/

noncomputable section
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

/-- The paired contents and complete unmatched string of Proposition 5.2,
computed on the original two compact rows, with the cutoff chosen canonically. -/
theorem original_residual_contents {p q : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β) (hab : zeroLength β ≤ zeroLength α) :
    let a := zeroLength α
    let b := zeroLength β
    let s := retainedRank β a
    let hs := (retainedRank_bounds hβ hab).2.2
    let hb := (retainedRank_bounds hβ hab).1
    let k := fun i ↦ β (positiveIndex hs hb i)
    let r := fun i ↦ i.val + 1 + k i / 2
    let e := fun i ↦ k i % 2
    (∀ i d, d ≤ e i → splitSymplecticContent (sites α β) (2 * b + 2 * r i + d) =
      ((k i : ℝ) + 1) / 2) ∧
      ∃ E : Fin (a - s) ≃o ↥(Finset.Icc 1 (a - b) \ Finset.univ.image r),
        ∀ j, splitSymplecticContent (sites α β) (2 * b + 2 * (E j).val) = (j.val : ℝ) + 1 := by
  intro a b s hs hb k r e
  let exterior := prefixSites α a + prefixSites β s
  have hp : sites α β = residualSites b (a - b) r e exterior := original_residual_sites hα hβ hab
  have hr : StrictMono r := positive_positions_strictMono hβ hs hb
  have hr₀ (i) : 1 ≤ r i := by dsimp [r]; omega
  have hcut (j : Fin q) (hj : q - s ≤ j.val) : site β j < 2 * a + 2 :=
    (retained_iff_tail hβ a j).mpr hj
  have hrP (i) : r i ≤ a - b := positive_positions_bound β hs hb hcut i
  have he (i) : e i ≤ 1 := by
    have := Nat.mod_lt (k i) (by decide : 0 < 2)
    dsimp [e]
    omega
  have hx (x) (hx : x ∈ exterior) : 2 * b + 2 * (a - b) + 1 < x := by
    have h := original_exterior_lower hα hβ hx
    have hab' : b ≤ a := hab
    omega
  constructor
  · intro i d hd
    have h := residual_pair_contents b r e exterior hr hr₀ hrP he hx i d hd
    rw [← hp, (positive_site_parameters β hs hb).2 i] at h
    exact h
  · have h := residual_unmatched_enumeration b r e exterior hr hr₀ hrP he hx
    have hsa : s ≤ a := (retainedRank_bounds hβ hab).2.1
    have hbs : b ≤ s := hb
    have hlen : (a - b) - (s - b) = a - s := by omega
    rw [← hp, hlen] at h
    exact h

end ClassicalFPP.SectionFive
