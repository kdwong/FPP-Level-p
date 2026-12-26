import ClassicalFPP.SectionSixFirstMultiplicity
import ClassicalFPP.SectionSixRetainedCoordinates

/-! Multiplicities on the small compact row in Lemma 6.3. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000

namespace ClassicalFPP.SectionSix
variable {a b u s v ε δ : ℕ} {α : Weight a} {β : Weight b}

theorem sum_tail_contents (hβ : Antitone β)
    (hs : s ≤ b) (hv : v ≤ s) (hz : v = zeroLength β) (f : ℝ → ℕ) :
    (∑ i, f (planeContent (tailWeight β hs i))) =
      (∑ i, f (planeContent (β (positiveIndex hs hv i)))) + v * f 0 := by
  let g (i : Fin (s - v)) := f (planeContent (β (positiveIndex hs hv i)))
  have hsum := sum_prefix_reverse_tail (fun i ↦ f (planeContent (tailWeight β hs i)))
    (g ∘ Fin.revPerm) (fun _ : Fin v ↦ f 0) (by omega)
    (by
      intro i
      dsimp only [g, Function.comp_apply, tailWeight, SectionFive.tailWeight]
      congr 3
      apply Fin.ext
      simp only [SectionFive.tailIndex, positiveIndex, SectionFive.positiveIndex,
        Fin.revPerm_apply, Fin.val_rev]
      omega)
    (by
      intro i
      have h0 : tailWeight β hs ⟨s - (i.val + 1), by omega⟩ = 0 := by
        apply (SectionFive.zero_iff_tail hβ _).mpr
        change b - zeroLength β ≤ b - s + (s - (i.val + 1))
        omega
      rw [h0, show planeContent 0 = 0 by norm_num [planeContent]])
  have he : (∑ i, (g ∘ Fin.revPerm) i) = ∑ i, g i :=
    Fintype.sum_equiv Fin.revPerm _ g (fun _ ↦ rfl)
  rw [hsum, he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem sum_small_contents (hα : Antitone α) (hβ : Antitone β) (hε : ε ≤ 1)
    (f : ℝ → ℕ) :
    let u := zeroLength α
    let hs := retained_le β u ε δ
    (∑ i, f (rowContent β α δ ε 0 (tailIndex hs i))) =
      ∑ i, f (planeContent (smallRow β u ε δ i)) := by
  intro u hs
  apply Finset.sum_congr rfl
  intro i _
  have hcut : site β δ (tailIndex hs i) < 2 * zeroLength α + ε := by
    apply (retained_iff_tail hβ _).mpr
    exact Nat.le_add_right _ _
  rw [rowContent_swap, sub_zero, retained_second_content hα hβ hε _ hcut]
  rfl

/-- The small row contributes all the plane centers, once each, and
exactly one zero for each odd line or trailing zero entry. -/
theorem IntegralDatum.HasShape.small_centers {R : IntegralDatum} {lam : Weight s}
    (shape : R.HasShape lam u ε δ) (f : ℝ → ℕ) :
    (∑ i, f (planeContent (lam i))) =
      (∑ i, f (R.center i)) + (R.odd.card + zeroLength lam) * f 0 := by
  have hl : R.r + (R.odd.card + zeroLength lam) = s := by
    rw [← add_assoc]
    exact shape.length
  have hsum := sum_prefix_reverse_tail (fun i ↦ f (planeContent (lam i)))
    (fun i ↦ f (R.center i)) (fun _ : Fin (R.odd.card + zeroLength lam) ↦ f 0) hl
    (by
      intro i
      rw [shape.planes i _ rfl]
      exact congrArg f (max_eq_right (R.center_bounds i).1.le))
    (by
      intro i
      let j : Fin s := ⟨s - (i.val + 1), by omega⟩
      change f (planeContent (lam j)) = f 0
      have hj : R.r ≤ j.val := by dsimp [j]; omega
      rcases lt_or_ge j.val R.height with h | h
      · rw [shape.ones j hj h, show planeContent 1 = 0 by norm_num [planeContent]]
      rw [shape.zeros j h, show planeContent 0 = 0 by norm_num [planeContent]])
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end ClassicalFPP.SectionSix
