import ClassicalFPP.SectionSixObstruction
import ClassicalFPP.SectionSixPermittedDirections
import ClassicalFPP.SectionFourUnitaryBlockSites

/-! Position of the two compact rows of a positive chain in the original rows. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SectionFour ClassicalFPP.UnitaryBlockDatum
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace ClassicalFPP.SectionSix

variable {p q a b ε δ : ℕ} {α : Weight a} {β : Weight b}
  {d : UnitaryBlockDatum p q} {s : ℝ}

/-- Each positive chain occupies an interval of each original row.
The two shifted unitary site lists have the same translation. -/
structure ChainPosition (α : Weight a) (β : Weight b) (ε δ : ℕ)
    (d : UnitaryBlockDatum p q) (s : ℝ) where
  top : Fin p ↪o Fin a
  bottom : Fin q ↪o Fin b
  shift : ℝ
  top_site : ∀ i, (site α ε (top i) : ℝ) = unitaryTopSite d.lowestWeight i + shift
  bottom_site : ∀ j, (site β δ (bottom j) : ℝ) = unitaryBottomSite d.lowestWeight j + shift
  top_content : ∀ i, rowContent α β ε δ 0 (top i) = (d.block (d.topBlock i)).content - s
  bottom_content : ∀ j, rowContent β α δ ε 0 (bottom j) = (d.block (d.bottomBlock j)).content - s
  positive : ∀ k, s < (d.block k).content
  top_maximal : ∀ i k, 0 < rowContent α β ε δ 0 k →
    |rowContent α β ε δ 0 (top i) - rowContent α β ε δ 0 k| ≤ 1 → k ∈ Set.range top
  bottom_maximal : ∀ j k, 0 < rowContent β α δ ε 0 k →
    |rowContent β α δ ε 0 (bottom j) - rowContent β α δ ε 0 k| ≤ 1 → k ∈ Set.range bottom

namespace ChainPosition
variable (C : ChainPosition α β ε δ d s)

theorem top_positive (i) : 0 < rowContent α β ε δ 0 (C.top i) := by
  rw [C.top_content]
  exact sub_pos.mpr (C.positive _)

theorem bottom_positive (j) : 0 < rowContent β α δ ε 0 (C.bottom j) := by
  rw [C.bottom_content]
  exact sub_pos.mpr (C.positive _)

/-- In a balanced block the top and bottom sites of the same ordinal
position differ by twice the orientation adjustment. -/
theorem mate_top (hd : d.IsValid) (k : Fin d.length)
    (he : (d.block k).topSize = (d.block k).bottomSize)
    (i : Fin p) (hi : d.topBlock i = k) :
    ∃ j, d.bottomBlock j = k ∧ (site α ε (C.top i) : ℝ) - site β δ (C.bottom j) =
      2 * (d.block k).orientationOffset := by
  have hm : i ∈ Finset.univ.filter (fun u ↦ d.topBlock u = k) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  rw [← Finset.map_orderEmbOfFin_univ _ (hd.2.2.1 k)] at hm
  obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hm
  let u := Fin.cast he t
  refine ⟨_, (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ (hd.2.2.2.1 k) u)).2, ?_⟩
  erw [C.top_site, C.bottom_site, unitaryDatum_top_progression d hd,
    unitaryDatum_bottom_progression d hd]
  unfold unitaryBlockTopProgression unitaryBlockBottomProgression
  rw [show u.val = t.val from rfl]
  have he' : ((d.block k).topSize : ℝ) = (d.block k).bottomSize := by exact_mod_cast he
  linarith

theorem mate_bottom (hd : d.IsValid) (k : Fin d.length)
    (he : (d.block k).topSize = (d.block k).bottomSize)
    (j : Fin q) (hj : d.bottomBlock j = k) :
    ∃ i, d.topBlock i = k ∧ (site α ε (C.top i) : ℝ) - site β δ (C.bottom j) =
      2 * (d.block k).orientationOffset := by
  have hm : j ∈ Finset.univ.filter (fun u ↦ d.bottomBlock u = k) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  rw [← Finset.map_orderEmbOfFin_univ _ (hd.2.2.2.1 k)] at hm
  obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hm
  let u := Fin.cast he.symm t
  refine ⟨_, (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ (hd.2.2.1 k) u)).2, ?_⟩
  erw [C.top_site, C.bottom_site, unitaryDatum_top_progression d hd,
    unitaryDatum_bottom_progression d hd]
  unfold unitaryBlockTopProgression unitaryBlockBottomProgression
  rw [show u.val = t.val from rfl]
  have he' : ((d.block k).topSize : ℝ) = (d.block k).bottomSize := by exact_mod_cast he
  linarith

def blocked (r : Bool) (k : Fin d.length) : Prop :=
  if r then ∃ i, d.topBlock i = k ∧ LowerObstruction α β ε δ (C.top i)
  else ∃ j, d.bottomBlock j = k ∧ LowerObstruction β α δ ε (C.bottom j)

include C in
theorem block_mem (hd : d.IsValid) (k : Fin d.length) :
    ∃ B ∈ sites α β ε δ, content (sites α β ε δ) (((ε : ℝ) + δ) / 2) B =
      (d.block k).content - s := by
  have h := (hd.1 k).1
  rw [← hd.2.2.1, ← hd.2.2.2.1] at h
  rcases Nat.add_pos_iff_pos_or_pos.mp h with h | h
  · obtain ⟨i, hi⟩ := Finset.card_pos.mp h
    have ht := C.top_content i
    rw [(Finset.mem_filter.mp hi).2, rowContent, sub_zero] at ht
    exact ⟨_, site_mem_sites α β _, ht⟩
  obtain ⟨j, hj⟩ := Finset.card_pos.mp h
  have ht := C.bottom_content j
  rw [(Finset.mem_filter.mp hj).2, rowContent_swap α β, sub_zero] at ht
  exact ⟨site β δ (C.bottom j), by rw [sites_swap]; exact site_mem_sites β α _, ht⟩

end ChainPosition

end ClassicalFPP.SectionSix
