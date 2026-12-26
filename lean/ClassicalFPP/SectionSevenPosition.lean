import ClassicalFPP.SectionSevenWalls
import ClassicalFPP.SectionSixChainPosition

/-! Positive chains for the half-integral lattice. A common translation
of the sites preserves all contents and differences of sites. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SectionFour (unitaryTopSite unitaryBottomSite)
open ClassicalFPP.SectionSix
set_option autoImplicit false

namespace ClassicalFPP.SectionSeven

variable {p q a b ε δ : ℕ} {α : Weight a} {β : Weight b}
  {d : UnitaryBlockDatum p q} {s : ℝ}

/-- Add a unit to each entry of the second row. -/
def addOne (β : Weight b) : Weight b := fun j ↦ β j + 1

theorem addOne_antitone (hb : Antitone β) : Antitone (addOne β) :=
  fun _ _ h ↦ Nat.add_le_add_right (hb h) _

theorem site_add (α : Weight a) (ε t : ℕ) (i : Fin a) :
    site α (ε + t) i = site α ε i + t := by unfold site; omega

theorem site_addOne (β : Weight b) (hδ : δ ≤ 1) (j : Fin b) :
    site (addOne β) 0 j = site β δ j + (1 - δ) := by unfold site addOne; omega

theorem sites_addOne (α : Weight a) (β : Weight b) (ε : ℕ) (hδ : δ ≤ 1) :
    sites α (addOne β) (ε + (1 - δ)) 0 =
      (sites α β ε δ).map (· + (1 - δ)) := by
  simp only [sites, rowSites, Multiset.map_add, Multiset.map_map, Function.comp_def,
    funext (site_add α ε (1 - δ)), funext (site_addOne β hδ)]

theorem content_addOne (α : Weight a) (β : Weight b) (ε : ℕ) (hδ : δ ≤ 1) (B : ℕ) :
    content (sites α (addOne β) (ε + (1 - δ)) 0)
        (((↑(ε + (1 - δ) : ℕ) : ℝ) + ↑(0 : ℕ)) / 2 - 0) (B + (1 - δ)) =
      content (sites α β ε δ) (((ε : ℝ) + δ) / 2 - 1 / 2) B := by
  let t := 1 - δ
  let S := sites α β ε δ
  have hc : (S.map (· + t)).count (B + t) = S.count B :=
    Multiset.count_map_eq_count' _ S (fun _ _ h ↦ Nat.add_right_cancel h) B
  have hl : ((S.map (· + t)).filter (· < B + t)).card = (S.filter (· < B)).card := by
    simp only [Multiset.filter_map, Multiset.card_map, Function.comp_apply,
      add_lt_add_iff_right]
  rw [sites_addOne _ _ _ hδ, content, content, rawContent, rawContent, hc, hl]
  congr 1
  push_cast [Nat.cast_sub hδ]
  ring

theorem first_content (α : Weight a) (β : Weight b) (ε : ℕ) (hδ : δ ≤ 1) (i : Fin a) :
    rowContent α (addOne β) (ε + (1 - δ)) 0 0 i = spinContent α β ε δ i := by
  rw [rowContent, site_add, content_addOne _ _ _ hδ]
  rfl

theorem second_content (α : Weight a) (β : Weight b) (ε : ℕ) (hδ : δ ≤ 1) (j : Fin b) :
    rowContent (addOne β) α 0 (ε + (1 - δ)) 0 j = spinContent β α δ ε j := by
  rw [rowContent_swap α, site_addOne _ hδ, content_addOne _ _ _ hδ,
    spinContent, rowContent_swap α]

/-- The embeddings of the rows of a unitary factor in the original rows,
with the determinant shift on its infinitesimal character. -/
structure Position (α : Weight a) (β : Weight b) (ε δ : ℕ)
    (d : UnitaryBlockDatum p q) (s : ℝ) where
  top : Fin p ↪o Fin a
  bottom : Fin q ↪o Fin b
  shift : ℝ
  top_site : ∀ i, (site α ε (top i) : ℝ) = unitaryTopSite d.lowestWeight i + shift
  bottom_site : ∀ j, (site β δ (bottom j) : ℝ) = unitaryBottomSite d.lowestWeight j + shift
  top_content : ∀ i, spinContent α β ε δ (top i) = (d.block (d.topBlock i)).content - s
  bottom_content : ∀ j, spinContent β α δ ε (bottom j) = (d.block (d.bottomBlock j)).content - s
  positive : ∀ k, s < (d.block k).content
  top_maximal : ∀ i k, 0 < spinContent α β ε δ k →
    |spinContent α β ε δ (top i) - spinContent α β ε δ k| ≤ 1 → k ∈ Set.range top
  bottom_maximal : ∀ j k, 0 < spinContent β α δ ε k →
    |spinContent β α δ ε (bottom j) - spinContent β α δ ε k| ≤ 1 → k ∈ Set.range bottom

namespace Position
variable (C : Position α β ε δ d s)

def translate (hδ : δ ≤ 1) : ChainPosition α (addOne β) (ε + (1 - δ)) 0 d s where
  top := C.top
  bottom := C.bottom
  shift := C.shift + ↑(1 - δ : ℕ)
  top_site i := by rw [site_add, Nat.cast_add, C.top_site, add_assoc]
  bottom_site j := by rw [site_addOne _ hδ, Nat.cast_add, C.bottom_site, add_assoc]
  top_content i := by rw [first_content _ _ _ hδ, C.top_content]
  bottom_content j := by rw [second_content _ _ _ hδ, C.bottom_content]
  positive := C.positive
  top_maximal i k := by simp only [first_content _ _ _ hδ]; exact C.top_maximal i k
  bottom_maximal j k := by simp only [second_content _ _ _ hδ]; exact C.bottom_maximal j k

theorem top_positive (i) : 0 < spinContent α β ε δ (C.top i) := by
  rw [C.top_content]
  exact sub_pos.mpr (C.positive _)

theorem bottom_positive (j) : 0 < spinContent β α δ ε (C.bottom j) := by
  rw [C.bottom_content]
  exact sub_pos.mpr (C.positive _)

theorem mate_top (hδ : δ ≤ 1) (hd : d.IsValid) (k : Fin d.length)
    (he : (d.block k).topSize = (d.block k).bottomSize)
    (i : Fin p) (hi : d.topBlock i = k) :
    ∃ j, d.bottomBlock j = k ∧ (site α ε (C.top i) : ℝ) - site β δ (C.bottom j) =
      2 * (d.block k).orientationOffset := by
  obtain ⟨j, hj, hm⟩ := (C.translate hδ).mate_top hd k he i hi
  refine ⟨j, hj, ?_⟩
  rw [site_add, site_addOne _ hδ, Nat.cast_add, Nat.cast_add, add_sub_add_right_eq_sub] at hm
  exact hm

theorem mate_bottom (hδ : δ ≤ 1) (hd : d.IsValid) (k : Fin d.length)
    (he : (d.block k).topSize = (d.block k).bottomSize)
    (j : Fin q) (hj : d.bottomBlock j = k) :
    ∃ i, d.topBlock i = k ∧ (site α ε (C.top i) : ℝ) - site β δ (C.bottom j) =
      2 * (d.block k).orientationOffset := by
  obtain ⟨i, hi, hm⟩ := (C.translate hδ).mate_bottom hd k he j hj
  refine ⟨i, hi, ?_⟩
  rw [site_add, site_addOne _ hδ, Nat.cast_add, Nat.cast_add, add_sub_add_right_eq_sub] at hm
  exact hm

include C in
theorem block_mem (hδ : δ ≤ 1) (hd : d.IsValid) (k : Fin d.length) :
    ∃ B ∈ sites α β ε δ, content (sites α β ε δ) (((ε : ℝ) + δ) / 2 - 1 / 2) B =
      (d.block k).content - s := by
  obtain ⟨B, hB, hc⟩ := (C.translate hδ).block_mem hd k
  rw [sites_addOne _ _ _ hδ] at hB
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hB
  refine ⟨x, hx, ?_⟩
  rw [← content_addOne _ _ _ hδ, sub_zero]
  exact hc

def blocked (r : Bool) (k : Fin d.length) : Prop :=
  if r then ∃ i, d.topBlock i = k ∧ Blocked α β ε δ (C.top i)
  else ∃ j, d.bottomBlock j = k ∧ Blocked β α δ ε (C.bottom j)

end Position
end ClassicalFPP.SectionSeven
