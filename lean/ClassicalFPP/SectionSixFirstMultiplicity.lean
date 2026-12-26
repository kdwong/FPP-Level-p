import ClassicalFPP.SectionSixContentMultiplicity
import ClassicalFPP.SectionSixContentBoundaries

/-! The first compact row in the retained orthogonal Cartan. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 2048

namespace ClassicalFPP.SectionSix
variable {a b ε δ : ℕ} {α : Weight a} {β : Weight b}

def firstContent (α : Weight a) (β : Weight b) (ε δ t : ℕ) : ℝ :=
  content (sites α β ε δ) (((ε : ℝ) + δ) / 2) (2 * t + ε)

def planeContent (k : ℕ) : ℝ := max 0 (((k : ℝ) - 1) / 2)

theorem firstContent_zero (hα : Antitone α) (hβ : Antitone β) (hε : ε ≤ 1)
    (hδ : δ ≤ 1) (hdim : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε)
    {t : ℕ} (ht : t < zeroLength β + (δ - ε)) :
    firstContent α β ε δ t = 0 := by
  have hlt : t < zeroLength α := by omega
  have ha : zeroLength α ≤ a := SectionFive.zeroLength_le α
  let i : Fin a := ⟨a - (t + 1), by omega⟩
  have hi : α i = 0 := by
    apply (SectionFive.zero_iff_tail hα i).mpr
    change a - zeroLength α ≤ a - (t + 1)
    omega
  have hs : site α ε i = 2 * t + ε := by
    rw [site, hi, zero_add]
    dsimp [i]
    omega
  have hcut : site α ε i < 2 * zeroLength β + δ := by rw [hs]; omega
  have h := retained_second_content hβ hα hδ i hcut
  rw [sites_swap α β, add_comm (δ : ℝ), hs, hi] at h
  unfold firstContent
  rw [h]
  norm_num

theorem firstContent_matched (hα : Antitone α) (hβ : Antitone β) (hε : ε ≤ 1)
    {i : Fin b} (hp : 1 ≤ β i) (hcut : site β δ i < 2 * zeroLength α + ε)
    {t : ℕ} (ht : site β δ i = 2 * t + ε ∨ site β δ i = 2 * t + ε + 1) :
    firstContent α β ε δ t = planeContent (β i) := by
  obtain ⟨B, hB, hpair, hr⟩ := retained_pair_rawContent hα hβ hε i hp hcut
  have he : B = 2 * t + ε := by
    rw [rowSites_split α (SectionFive.zeroLength_le α)] at hB
    have hz : tailWeight α (SectionFive.zeroLength_le α) = 0 := SectionFive.zero_tailWeight hα
    rw [hz, zero_rowSites] at hB
    rcases Multiset.mem_add.mp hB with hB | hB
    · have := prefix_zero_tail_lower hα hB
      omega
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hB
    omega
  unfold firstContent planeContent content
  rw [← he, hr]

/-- Each positive small-row entry contributes the same content to both
rows. The remaining positions give the zero tail and the full compact
string of the trivial SO(d) representation. -/
theorem sum_large_contents (hα : Antitone α) (hβ : Antitone β)
    (hε : ε ≤ 1) (hδ : δ ≤ 1) (hdim : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε)
    (f : ℝ → ℕ) :
    let u := zeroLength α
    let v := zeroLength β
    let s := retainedRank β u ε δ
    let hs := (retainedRank_bounds hβ hdim).2.2
    let hv := (retainedRank_bounds hβ hdim).1
    let σ := (ε - δ) + (δ - ε)
    (∑ i : Fin u, f (rowContent α β ε δ 0 (tailIndex (SectionFive.zeroLength_le α) i))) =
      (v + (δ - ε)) * f 0 +
      ((∑ i : Fin (s - v), f (planeContent (β (positiveIndex hs hv i)))) +
        ∑ j : Fin (u - s - (δ - ε)), f (fixedCoordinate σ j.val)) := by
  intro u v s hs hv σ
  let w := v + (δ - ε)
  let r := pairPosition β hs hv σ
  have hp : 2 * s + δ ≤ 2 * u + ε := (retainedRank_bounds hβ hdim).2.1
  have hv' : v ≤ s := hv
  have hw : w + (s - v) + (u - s - (δ - ε)) = u := by unfold w; omega
  have hi : Function.Injective r := (pairPosition_strictMono hβ hs hv σ).injective
  have hr (i : Fin (s - v)) : 1 ≤ r i ∧ r i ≤ u - w := by
    unfold w
    rw [← Nat.sub_sub]
    exact (original_pair_position_bounds hβ hε hδ hdim).2 i
  have en : ∃ E : Fin (u - s - (δ - ε)) ≃o ↥(Finset.Icc 1 (u - v - (δ - ε)) \ Finset.univ.image r),
      ∀ j, firstContent α β ε δ (w + (E j).val - 1) = fixedCoordinate σ j.val :=
    original_unmatched_enumeration hα hβ hε hδ hdim
  have hws : u - v - (δ - ε) = u - w := Nat.sub_sub _ _ _
  rw [hws] at en
  obtain ⟨E, hE⟩ := en
  let g := fun t ↦ f (firstContent α β ε δ t)
  have hsum := sum_first_positions hw r hi hr
    E
    (fun i ↦ f (rowContent α β ε δ 0 (tailIndex (SectionFive.zeroLength_le α) i))) g
    (by
      intro i
      have hz : tailWeight α (SectionFive.zeroLength_le α) = 0 := SectionFive.zero_tailWeight hα
      rw [rowContent, sub_zero, ← tailWeight_site, hz]
      simp only [g, firstContent, site, Pi.zero_apply, zero_add, u, zeroLength])
  rw [hsum]
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)
  · have hz (i : Fin w) : g i.val = f 0 :=
      congrArg f (firstContent_zero hα hβ hε hδ hdim i.isLt)
    simp only [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, w]
  · apply Finset.sum_congr rfl
    intro i _
    have hcut : site β δ (positiveIndex hs hv i) < 2 * u + ε := by
      apply (retained_iff_tail hβ _).mpr
      change b - s ≤ b - v - (i.val + 1)
      have hs' : s ≤ b := hs
      omega
    have hpar := original_pair_parameters hβ hs hv rfl hε hδ
    apply congrArg f
    apply firstContent_matched hα hβ hε (positive_coordinate hβ hs hv rfl i) hcut
    have he : site β δ (positiveIndex hs hv i) =
        2 * (w + r i - 1) + ε + pairParity β hs hv σ i := hpar.2.1 i
    have hc : pairParity β hs hv σ i ≤ 1 := hpar.1 i
    omega
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg f (hE j)

end ClassicalFPP.SectionSix
