import ClassicalFPP.SectionSevenContents
import ClassicalFPP.SectionSevenPlanes
import ClassicalFPP.SectionSixUnmatched

/-! Lemma 7.3. The complete residual blocks on the original mixed rows. -/

noncomputable section
open ClassicalFPP.SectionSix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

variable {p q : ℕ} {α : Weight p} {β : Weight q}

/-- The even row is first. The site s of the odd half-spin string
has coordinate 2s-1 in the translated lattice. -/
def oddSite (t : ℕ) := 2 * (t - 1) + 1

/-- The cut in Lemma 7.3 is made in the original two ordered rows. -/
structure Cut (α : Weight p) (β : Weight q) : Prop where
  even : Antitone α
  odd : Antitone β
  positive : ∀ i, 0 < spinContent α β 0 1 i
  exposed : 0 < zeroLength β

def rank (α : Weight p) (β : Weight q) := retainedRank α (zeroLength β) 1 0

def multiplicity (α : Weight p) (β : Weight q) := zeroLength β - rank α β

def diagram (α : Weight p) (β : Weight q) := sites β α 1 0

namespace Cut

variable (C : Cut α β)
include C

theorem no_half : zeroLength α = 0 := even_no_half C.even C.odd C.positive

theorem dim : 2 * zeroLength α + 0 ≤ 2 * zeroLength β + 1 := by rw [C.no_half]; omega

theorem size : rank α β ≤ p := (retainedRank_bounds C.even C.dim).2.2

theorem fit : rank α β ≤ zeroLength β := by
  have := (retainedRank_bounds C.even C.dim).2.1
  unfold rank; omega

theorem index_iff (i : Fin p) :
    site α 0 i ≤ 2 * zeroLength β ↔ p - rank α β ≤ i.val :=
  (Nat.lt_succ_iff.symm.trans (retained_iff_tail (u := zeroLength β) (ε := 1) (δ := 0) C.even i))

/-- The rows of the retained group and the residual dimension 2m+1. -/
theorem residual :
    diagram α β = (prefixSites β 1 (zeroLength β) + prefixSites α 0 (rank α β)) +
      (rowSites (0 : Weight (zeroLength β)) 1 + rowSites (tailWeight α C.size) 0) ∧
    2 * zeroLength β + 1 - 2 * rank α β = 2 * multiplicity α β + 1 := by
  exact ⟨original_residual_sites C.odd C.even C.dim, by
    have := C.fit; unfold multiplicity; omega⟩

/-- In decreasing order, the degree is the original integral part plus one. -/
def degree (i : Fin (rank α β)) := α (tailIndex C.size i) + 1

theorem ordered : Antitone C.degree := by
  intro i j hij
  exact Nat.add_le_add_right (C.even (show tailIndex C.size i ≤ tailIndex C.size j from
    Nat.add_le_add_left (show i.val ≤ j.val from hij) _)) _

theorem retained (i : Fin (rank α β)) : site α 0 (tailIndex C.size i) < 2 * zeroLength β + 1 :=
  (retained_iff_tail C.even _).mpr (Nat.le_add_right _ _)

theorem lower (i : Fin p) : 1 ≤ α i := by
  by_contra! h
  have := (SectionFive.zero_iff_tail C.even i).mp (by omega)
  change p - zeroLength α ≤ i.val at this
  rw [C.no_half] at this
  omega

theorem degrees (i : Fin (rank α β)) : 2 ≤ C.degree i ∧ C.degree i ≤ 2 * multiplicity α β + 3 := by
  have h := (retained_weight_bound C.even C.dim).2 i
  change α (tailIndex C.size i) ≤ 2 * zeroLength β + 1 - (2 * rank α β + 0) + 1 at h
  have := C.lower (tailIndex C.size i)
  have := C.fit
  unfold degree multiplicity
  omega

/-- The two sites of each pair, before and after translation by 1/2. -/
theorem pair (i : Fin (rank α β)) :
    let X := site α 0 (tailIndex C.size i)
    ∃ B ∈ rowSites β 1, (X = B ∨ X = B + 1) ∧
      content (diagram α β) 0 X = centre (C.degree i) ∧
      content (diagram α β) 0 B = centre (C.degree i) := by
  let j := tailIndex C.size i
  intro X
  obtain ⟨B, hB, alt, eq⟩ := retained_pair_rawContent C.odd C.even (by decide) j
    (C.lower j) (C.retained i)
  have he : rawContent (diagram α β) ((((1 : ℕ) : ℝ) + ((0 : ℕ) : ℝ)) / 2) X =
      ((α j : ℝ) - 1) / 2 := retained_second_rawContent C.odd C.even (by decide) j (C.retained i)
  have aux (Y : ℕ) (hY : rawContent (diagram α β) (1 / 2) Y = ((α j : ℝ) - 1) / 2) :
      content (diagram α β) 0 Y = centre (C.degree i) := by
    have ht := rawContent_twist (diagram α β) (1 / 2) (1 / 2) Y
    rw [sub_self, hY] at ht
    rw [content, ht, max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) (α j)])]
    change _ = (((α j + 1 : ℕ) : ℝ) - 1) / 2
    push_cast
    ring
  exact ⟨B, hB, alt, aux X (by simpa using he), aux B (by simpa [diagram] using eq)⟩

/-- Pairs are now enumerated in increasing site order. -/
def position := pairPosition α C.size (Nat.zero_le _) 1
def parity := pairParity α C.size (Nat.zero_le _) 1

theorem positions :
    StrictMono C.position ∧ ∀ i : Fin (rank α β),
    (i.val + 1 ≤ C.position i ∧ C.position i ≤ i.val + 1 + multiplicity α β) ∧
    C.parity i ≤ 1 ∧
    site α 0 (tailIndex C.size i.rev) = oddSite (C.position i) + C.parity i ∧
    C.degree i.rev = 2 * (C.position i - (i.val + 1)) + 2 + C.parity i := by
  have hp := original_pair_parameters C.even C.size (Nat.zero_le _) C.no_half.symm
    (ε := 1) (δ := 0) (by decide) (by decide)
  simp only [Nat.sub_zero, Nat.zero_sub, Nat.zero_add, Nat.reduceAdd] at hp
  refine ⟨pairPosition_strictMono C.even C.size _ _, fun i ↦ ?_⟩
  have he : tailIndex C.size i.rev = positiveIndex C.size (Nat.zero_le _) i := by
    apply Fin.ext
    simp only [tailIndex, SectionFive.tailIndex, positiveIndex, SectionFive.positiveIndex, Fin.val_rev]
    have := C.size
    omega
  refine ⟨?_, hp.1 i, ?_, ?_⟩
  · have hb := (C.degrees i.rev).2
    rw [degree, he] at hb
    unfold position pairPosition
    omega
  · rw [he]
    exact hp.2.1 i
  rw [degree, he, hp.2.2 i]
  unfold parity position
  omega

/-- The order isomorphism retains each unmatched odd site exactly once. -/
theorem unmatched :
    ∃ e : Fin (multiplicity α β) ≃o
        ↥(Finset.Icc 1 (zeroLength β) \ Finset.univ.image C.position),
      ∀ j, content (diagram α β) 0 (oddSite (e j).val) = (j.val : ℝ) + 1 := by
  have h := original_unmatched_enumeration C.odd C.even (by decide) (by decide) C.dim
  have h' : ∃ e : Fin (multiplicity α β) ≃o
      ↥(Finset.Icc 1 (zeroLength β) \ Finset.univ.image C.position),
      ∀ j, content (diagram α β) (1 / 2) (oddSite (e j).val) = 1 / 2 + (j.val : ℝ) := by
    suffices ∀ (v : ℕ) (hv : v ≤ rank α β), v = 0 →
        (∃ e : Fin (multiplicity α β) ≃o
          ↥(Finset.Icc 1 (zeroLength β - v) \ Finset.univ.image (pairPosition α C.size hv 1)),
          ∀ j, content (diagram α β) (1 / 2) (oddSite (v + (e j).val)) = 1 / 2 + (j.val : ℝ)) →
        ∃ e : Fin (multiplicity α β) ≃o
          ↥(Finset.Icc 1 (zeroLength β) \ Finset.univ.image C.position),
          ∀ j, content (diagram α β) (1 / 2) (oddSite (e j).val) = 1 / 2 + (j.val : ℝ) by
      apply this (zeroLength α) (retainedRank_bounds C.even C.dim).1 C.no_half
      simp only [Nat.sub_zero, Nat.zero_sub, Nat.cast_zero, Nat.cast_one, add_zero] at h
      exact h
    rintro _ hv rfl ht
    simpa only [Nat.sub_zero, Nat.zero_add, position] using ht
  obtain ⟨e, he⟩ := h'
  refine ⟨e, fun j ↦ ?_⟩
  let B := oddSite (e j).val
  have val : content (diagram α β) (1 / 2) B = 1 / 2 + (j.val : ℝ) := he j
  have hp : 0 < (1 : ℝ) / 2 + j.val := by positivity
  have eq : rawContent (diagram α β) (1 / 2) B = 1 / 2 + (j.val : ℝ) := by
    rw [← val] at hp
    unfold content at val hp
    rw [max_eq_right ((lt_max_iff.mp hp).resolve_left (lt_irrefl _)).le] at val
    exact val
  have ht := rawContent_twist (diagram α β) (1 / 2) (1 / 2) B
  rw [sub_self, eq] at ht
  change content (diagram α β) 0 B = _
  rw [content, ht, max_eq_right (by positivity)]
  ring

/-- The half-integral shift preserves strict separation at the original
cut. Consequently no content block is split by the cut. -/
theorem separated {X Y : ℕ} (hX : X ∈ retainedSites β α 1 0) (hY : Y ∈ exteriorSites β α 1 0) :
    content (diagram α β) 0 X < content (diagram α β) 0 Y := by
  have gap := retained_exterior_content_gap C.odd C.even C.dim hX hY
  norm_num only [Nat.cast_zero, Nat.cast_one, add_zero] at gap
  have hy := (lt_max_iff.mp (show 0 < content (diagram α β) (1 / 2) Y from
    lt_of_le_of_lt (content_nonneg _ _ _) gap)).resolve_left (lt_irrefl _)
  have ht (Z) := rawContent_twist (diagram α β) (1 / 2) (1 / 2) Z
  simp only [sub_self] at ht
  have hx := lt_of_le_of_lt (le_max_right _ _) gap
  change rawContent (diagram α β) (1 / 2) X < max 0 (rawContent (diagram α β) (1 / 2) Y) at hx
  rw [max_eq_right hy.le] at hx
  rw [content, content, ht, ht, max_eq_right (by linarith : 0 ≤ rawContent (diagram α β) (1 / 2) Y + 1 / 2)]
  exact max_lt (by linarith) (add_lt_add_left hx _)

end Cut
end ClassicalFPP.SectionSeven
