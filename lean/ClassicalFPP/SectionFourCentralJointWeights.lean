import ClassicalFPP.MixedCartanJointCentralizer
import ClassicalFPP.SplitAxisMultiplicities

/-! Separation of the actual central compact and regular split weights. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

/-- The two axes of a paired split eigenspace have different signed
compact contents. -/
theorem central_pair_signedContents_ne {j b : ℕ} (mu : Fin n → ℤ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (q : Fin (n - s)) (hq : q.val < s) :
    signedContent mu (centralSplitAxisRepresentative s q) ≠
      signedContent mu (centralSplitAxisRepresentative s q).rev := by
  let r := centralSplitAxisRepresentative s q
  have hl : r.val < s := hq
  have hr : n - s ≤ r.rev.val := by
    have hv : r.val = q.val := rfl
    simp only [Fin.val_rev]
    omega
  have hfirst : s ≤ r.rev.val := by omega
  rw [central_normal_signedContent mu hlen hform r,
    central_normal_signedContent mu hlen hform r.rev]
  simp only [if_pos hl, if_neg (not_lt_of_ge hfirst), if_neg (not_lt_of_ge hr)]
  norm_num

/-- On positive split axes, the regular split parameter together with
the compact content separates every original coordinate axis. -/
theorem central_positive_joint_injective {j b : ℕ} (mu : Fin n → ℤ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    {i k : Fin n}
    (hd : centralRegularSplitCoefficient s hs i = centralRegularSplitCoefficient s hs k)
    (hc : signedContent mu i = signedContent mu k) : i = k := by
  let q := centralSplitAxis s hs i
  have hi : centralSplitAxis s hs i = q := rfl
  have hk : centralSplitAxis s hs k = q := by
    exact (centralRegularSplitCoefficient_eq_iff s hs i k).mp hd |>.symm.trans hi
  rcases (centralSplitAxis_eq_iff s hs q i).mp hi with hi | ⟨hq, hi⟩
  · rcases (centralSplitAxis_eq_iff s hs q k).mp hk with hk | ⟨hq, hk⟩
    · exact hi.trans hk.symm
    · exfalso
      rw [hi, hk] at hc
      exact (central_pair_signedContents_ne s mu hlen hform q hq) hc
  · rcases (centralSplitAxis_eq_iff s hs q k).mp hk with hk | ⟨hq, hk⟩
    · exfalso
      rw [hi, hk] at hc
      exact (central_pair_signedContents_ne s mu hlen hform q hq) hc.symm
    · exact hi.trans hk.symm

/-- The two elements in the common symplectic Cartan have pairwise
distinct joint weights on all positive and negative defining axes. -/
theorem central_signed_joint_separates {j b : ℕ} (mu : Fin n → ℤ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) :
    MixedCartanJointCentralizer.Separates
      (Sum.elim (fun i ↦ ((centralRegularSplitCoefficient s hs i : ℝ) : ℂ))
        (fun i ↦ -((centralRegularSplitCoefficient s hs i : ℝ) : ℂ)))
      (Sum.elim (fun i ↦ ((signedContent mu i : ℝ) : ℂ))
        (fun i ↦ -((signedContent mu i : ℝ) : ℂ))) := by
  intro p q hpq
  rcases p with i | i <;> rcases q with k | k
  · have hik : i ≠ k := fun e ↦ hpq (congrArg Sum.inl e)
    by_cases hd : centralRegularSplitCoefficient s hs i = centralRegularSplitCoefficient s hs k
    · right
      intro he
      apply hik (central_positive_joint_injective s hs mu hlen hform hd _)
      exact Complex.ofReal_injective he
    · left
      intro he
      exact hd (Complex.ofReal_injective he)
  · left
    intro he
    change ((centralRegularSplitCoefficient s hs i : ℝ) : ℂ) =
      -((centralRegularSplitCoefficient s hs k : ℝ) : ℂ) at he
    have hr : centralRegularSplitCoefficient s hs i =
        -centralRegularSplitCoefficient s hs k :=
      Complex.ofReal_injective (by simpa only [Complex.ofReal_neg] using he)
    have hi := centralRegularSplitCoefficient_pos s hs i
    have hk := centralRegularSplitCoefficient_pos s hs k
    linarith
  · left
    intro he
    change -((centralRegularSplitCoefficient s hs i : ℝ) : ℂ) =
      ((centralRegularSplitCoefficient s hs k : ℝ) : ℂ) at he
    have hr : -centralRegularSplitCoefficient s hs i =
        centralRegularSplitCoefficient s hs k :=
      Complex.ofReal_injective (by simpa only [Complex.ofReal_neg] using he)
    have hi := centralRegularSplitCoefficient_pos s hs i
    have hk := centralRegularSplitCoefficient_pos s hs k
    linarith
  · have hik : i ≠ k := fun e ↦ hpq (congrArg Sum.inr e)
    by_cases hd : centralRegularSplitCoefficient s hs i = centralRegularSplitCoefficient s hs k
    · right
      intro he
      apply hik (central_positive_joint_injective s hs mu hlen hform hd _)
      exact Complex.ofReal_injective (neg_injective he)
    · left
      intro he
      exact hd (Complex.ofReal_injective (neg_injective he))

end ClassicalFPP.SectionFour
