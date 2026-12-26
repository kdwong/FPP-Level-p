import ClassicalFPP.SectionSevenChains
import ClassicalFPP.SectionSevenMinimal
import ClassicalFPP.SectionSevenSites

/-! The zero block of a genuine representation. The line exponents are
the absolute values of all coordinates of content zero, with multiplicity. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SectionSix
set_option autoImplicit false
set_option maxHeartbeats 550000

namespace ClassicalFPP.SectionSeven

variable {ι : Type} [Fintype ι]

def zeroSet (c : ι → ℝ) := Finset.univ.filter fun i ↦ c i = 0

def zeroEnum (c : ι → ℝ) : Fin (zeroSet c).card ≃ ↥(zeroSet c) :=
  (zeroSet c).equivFin.symm

/-- In this line datum the set of odd characters is unused. The
genuine character of the sign group is treated separately. -/
def lines (d : ℕ) (c v : ι → ℝ) : IntegralDatum where
  d := d
  r := 0
  f := (zeroSet c).card
  l := Fin.elim0
  y := Fin.elim0
  x := fun i ↦ |v (zeroEnum c i)|
  odd := ∅
  degrees := fun i ↦ i.elim0
  ordered := fun i ↦ i.elim0
  plane_nonneg := fun i ↦ i.elim0
  line_nonneg := fun _ ↦ abs_nonneg _
  odd_bound := by simp

theorem lines_coordinates {d : ℕ} {c v : ι → ℝ} (hd : d ≤ 1) (hc : ∀ i, 0 ≤ c i) :
    (lines d c v).InCoordinates c v := by
  refine ⟨hc, ?_, ?_, ?_, ?_⟩
  · intro i hi
    let k : ↥(zeroSet c) := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    right
    refine ⟨(zeroEnum c).symm k, ?_⟩
    change |v i| = |v (zeroEnum c ((zeroEnum c).symm k))|
    rw [Equiv.apply_symm_apply]
  · intro j
    exact False.elim (by have hj := j.isLt; change j.val < d / 2 at hj; omega)
  · exact ⟨⟨fun i ↦ (zeroEnum c i).val, fun _ _ h ↦
      (zeroEnum c).injective (Subtype.ext h)⟩, fun i ↦ ⟨(Finset.mem_filter.mp
        (zeroEnum c i).property).2, rfl⟩⟩
  exact fun i ↦ Fin.elim0 i

theorem line_motion {D : IntegralDatum} {I : Finset (Fin D.f)} (hr : D.r = 0)
    (h : D.Admissible I) : LineMotion D.d D.x I := by
  refine ⟨h.nonempty, D.line_nonneg, fun hd ho ↦ h.fixed_zero hd ?_, ?_, h.line, h.sum⟩
  · simpa [IntegralDatum.c, hr] using ho
  intro i hi hd
  exact lt_trans (by positivity) (h.sphere i hi hd)

variable {a b ε δ : ℕ} {α : Weight a} {β : Weight b}

theorem contents_nonneg (α : Weight a) (β : Weight b) (ε δ : ℕ) :
    ∀ i, 0 ≤ contents α β ε δ i := by
  rintro ((i | j) | k)
  · exact le_max_left _ _
  · exact le_max_left _ _
  exact le_rfl

/-- The unpaired coordinate in odd--odd signature belongs to the
zero block. It contributes one to the split rank. -/
theorem zero_card (ha : Antitone α) (hb : Antitone β) (he : ε ≤ 1) (hd : δ ≤ 1) :
    (zeroSet (contents α β ε δ)).card =
      zeroRank α β ε δ + zeroRank β α δ ε + ε * δ := by
  rw [← zeroRank_eq_card ha hb he hd, ← zeroRank_eq_card hb ha hd he, zeroSet]
  have h {I : Type} [Fintype I] (p : I → Prop) [DecidablePred p] :
      (Finset.univ.filter p).card = ∑ i, if p i then 1 else 0 := by simp
  rw [h, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [contents]
  rw [h, h (fun j ↦ spinContent β α δ ε j = 0)]
  rfl

theorem zero_dimensions (ha : Antitone α) (hb : Antitone β) (he : ε ≤ 1) (hd : δ ≤ 1) :
    let f := (zeroSet (contents α β ε δ)).card
    let d := (ε + δ) % 2
    let p := 2 * zeroRank α β ε δ + ε
    let q := 2 * zeroRank β α δ ε + δ
    min p q = f ∧ max p q = f + d ∧
      (p ≤ q → zeroRank α β ε δ = zeroLength α ∨ p = q) ∧
      (q ≤ p → zeroRank β α δ ε = zeroLength β ∨ p = q) := by
  rw [zero_card ha hb he hd]
  interval_cases ε <;> interval_cases δ <;> dsimp [zeroRank] <;> omega

theorem lines_split {v : FullIndex a b ε δ → ℝ}
    (ha : Antitone α) (hb : Antitone β) (he : ε ≤ 1) (hd : δ ≤ 1)
    (hzero : ε = 1 → δ = 1 → ∃ i, contents α β ε δ i = 0 ∧ v i = 0) :
    (lines ((ε + δ) % 2) (contents α β ε δ) v).SplitZero := by
  intro h ho
  change (ε + δ) % 2 = 0 at h
  simp only [IntegralDatum.c, lines, zero_card ha hb he hd, zeroRank] at ho
  have eq : ε = 1 ∧ δ = 1 := by
    interval_cases ε <;> interval_cases δ <;> simp at *
    omega
  obtain ⟨i, hi, hz⟩ := hzero eq.1 eq.2
  let c := contents α β ε δ
  let k : ↥(zeroSet c) := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  refine ⟨(zeroEnum c).symm k, ?_⟩
  change |v (zeroEnum c ((zeroEnum c).symm k))| = 0
  rw [Equiv.apply_symm_apply, abs_eq_zero]
  exact hz

/-- Apply the two gap arguments to the actual zero coordinates. In
mixed signature the even row is placed first. -/
theorem reduction_of_split_zero [Nonempty (FullIndex a b ε δ)] {v : FullIndex a b ε δ → ℝ}
    (ha : Antitone α) (hb : Antitone β) (order : ε ≤ δ) (hd : δ ≤ 1)
    (h₀ : (lines ((ε + δ) % 2) (contents α β ε δ) v).SplitZero)
    (out : IntegralDatum.Violation ((ε + δ) % 2) v)
    (est : ChainEstimates ((ε + δ) % 2) (contents α β ε δ) v (Exposed α β ε δ))
    (good : ¬ IntegralDatum.Separated (contents α β ε δ) v)
    (minimal : let D := lines ((ε + δ) % 2) (contents α β ε δ) v
      ∀ I, ¬ LineMotion D.d D.x I) :
    ε = 0 ∧ δ = 1 ∧ Cut α β ∧ ∃ h, Exceptional (contents α β ε δ) v h := by
  obtain ⟨hm, wall, h, exc⟩ := spin_reduction
    (lines_coordinates (by omega) (contents_nonneg α β ε δ))
    h₀ (by change (ε + δ) % 2 ≤ 1; omega) rfl out est good
    (fun I h ↦ minimal I (line_motion rfl h))
  change (ε + δ) % 2 = 1 at hm
  obtain rfl : ε = 0 := by omega
  obtain rfl : δ = 1 := by omega
  exact ⟨rfl, rfl, ⟨ha, hb, fun i ↦ exc.positive (.inl (.inl i)),
    (wall.resolve_left (by simp)).2⟩, h, exc⟩

theorem reduction [Nonempty (FullIndex a b ε δ)] {v : FullIndex a b ε δ → ℝ}
    (ha : Antitone α) (hb : Antitone β) (order : ε ≤ δ) (hd : δ ≤ 1)
    (hzero : ε = 1 → δ = 1 → ∃ i, contents α β ε δ i = 0 ∧ v i = 0)
    (out : IntegralDatum.Violation ((ε + δ) % 2) v)
    (est : ChainEstimates ((ε + δ) % 2) (contents α β ε δ) v (Exposed α β ε δ))
    (good : ¬ IntegralDatum.Separated (contents α β ε δ) v)
    (minimal : let D := lines ((ε + δ) % 2) (contents α β ε δ) v
      ∀ I, ¬ LineMotion D.d D.x I) :
    ε = 0 ∧ δ = 1 ∧ Cut α β ∧ ∃ h, Exceptional (contents α β ε δ) v h :=
  reduction_of_split_zero ha hb order hd (lines_split ha hb (order.trans hd) hd hzero)
    out est good minimal

end ClassicalFPP.SectionSeven
