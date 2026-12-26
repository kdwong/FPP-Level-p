import ClassicalFPP.SectionFiveSites
import ClassicalFPP.SectionFourPlateauDecomposition

/-! The original two-row site decomposition of Proposition 5.2. -/

noncomputable section
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

/-- Sites preceding the terminal subrow of length `s`. -/
def prefixSites {n : ℕ} (α : Weight n) (s : ℕ) : Multiset ℕ :=
  SectionFour.segmentMultiset (site α) 0 (n - s) (by omega)

theorem rowSites_split {n s : ℕ} (α : Weight n) (hs : s ≤ n) :
    rowSites α = prefixSites α s + rowSites (tailWeight α hs) := by
  have h := SectionFour.segmentMultiset_prefix_split (site α) (n - s) (Nat.sub_le n s)
  simp only [Nat.sub_sub_self hs] at h
  change rowSites α = prefixSites α s + _ at h
  rw [h]
  congr 1
  apply congrArg (Multiset.map · Finset.univ.val)
  funext i
  exact (tailWeight_site α hs i).symm

theorem tailWeight_tail {n s b : ℕ} (α : Weight n) (hs : s ≤ n) (hb : b ≤ s) :
    tailWeight (tailWeight α hs) hb = tailWeight α (hb.trans hs) := by
  funext i
  change α _ = α _
  congr 1
  apply Fin.ext
  dsimp [tailIndex]
  omega

theorem zero_rowSites (n : ℕ) : rowSites (0 : Weight n) = tailSites n := by
  change Finset.univ.val.map (site (0 : Weight n)) = _
  have he : site (0 : Weight n) = (fun i : Fin n ↦ 2 * (i.val + 1)) ∘ Fin.revPerm := by
    funext i
    have := i.isLt
    simp only [site, Pi.zero_apply, zero_add, Function.comp_apply, Fin.revPerm_apply, Fin.val_rev]
    omega
  rw [he, ← Multiset.map_map, Multiset.map_univ_val_equiv]
  rfl

theorem tailSites_split {a b : ℕ} (hb : b ≤ a) :
    tailSites a = tailSites b + Finset.univ.val.map (fun i : Fin (a - b) ↦ 2 * b + 2 * (i.val + 1)) := by
  have h := SectionFour.segmentMultiset_prefix_split (fun i : Fin a ↦ 2 * (i.val + 1)) b hb
  change tailSites a = _ at h
  rw [h]
  congr 1
  · apply congrArg (Multiset.map · Finset.univ.val)
    funext i
    dsimp only
    omega
  · apply congrArg (Multiset.map · Finset.univ.val)
    funext i
    dsimp only
    omega

/-- The positive retained sites, enumerated increasingly. -/
def positiveSites {q s b : ℕ} (β : Weight q) (hs : s ≤ q) (hb : b ≤ s) : Multiset ℕ :=
  Finset.univ.val.map (fun i ↦ site β (positiveIndex hs hb i))

private theorem positiveSites_eq_prefix {q s b : ℕ} (β : Weight q)
    (hs : s ≤ q) (hb : b ≤ s) :
    prefixSites (tailWeight β hs) b = positiveSites β hs hb := by
  let f := fun i : Fin (s - b) ↦ site β (positiveIndex hs hb i)
  have he : prefixSites (tailWeight β hs) b = Finset.univ.val.map (f ∘ Fin.revPerm) := by
    unfold prefixSites SectionFour.segmentMultiset
    apply congrArg (Multiset.map · Finset.univ.val)
    funext i
    have hi := i.isLt
    simp only [Nat.zero_add]
    change site (tailWeight β hs) ⟨i.val, by omega⟩ = f (Fin.revPerm i)
    rw [tailWeight_site]
    dsimp only [f]
    congr 1
    apply Fin.ext
    simp only [tailIndex, positiveIndex, Fin.revPerm_apply, Fin.val_rev]
    omega
  rw [he, ← Multiset.map_map, Multiset.map_univ_val_equiv]
  rfl

theorem rowSites_positive_split {q s b : ℕ} (β : Weight q) (hs : s ≤ q) (hb : b ≤ s) :
    rowSites β = prefixSites β s + positiveSites β hs hb + rowSites (tailWeight β (hb.trans hs)) := by
  rw [rowSites_split β hs, rowSites_split (tailWeight β hs) hb,
    tailWeight_tail, positiveSites_eq_prefix, add_assoc]

/-- Both original compact rows give exactly the residual site multiset.
The exterior multiset consists of the two discarded row prefixes. -/
theorem original_residual_sites {p q : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β) (hab : zeroLength β ≤ zeroLength α) :
    let a := zeroLength α
    let b := zeroLength β
    let s := retainedRank β a
    let hs := (retainedRank_bounds hβ hab).2.2
    let hb := (retainedRank_bounds hβ hab).1
    let k := fun i ↦ β (positiveIndex hs hb i)
    let r := fun i ↦ i.val + 1 + k i / 2
    let e := fun i ↦ k i % 2
    sites α β = residualSites b (a - b) r e (prefixSites α a + prefixSites β s) := by
  intro a b s hs hb k r e
  have hA : rowSites α = prefixSites α a + tailSites a := by
    rw [rowSites_split α (zeroLength_le α), zero_tailWeight hα, zero_rowSites]
  have hB : rowSites β = prefixSites β s + positiveSites β hs hb + tailSites b := by
    rw [rowSites_positive_split β hs hb, zero_tailWeight hβ, zero_rowSites]
  have hQ : positiveSites β hs hb =
      Finset.univ.val.map (fun i ↦ 2 * b + 2 * r i + e i) := by
    apply congrArg (Multiset.map · Finset.univ.val)
    funext i
    exact (positive_site_parameters β hs hb).1 i
  have ht : tailSites a = tailSites b +
      Finset.univ.val.map (fun i : Fin (a - b) ↦ 2 * b + 2 * (i.val + 1)) := tailSites_split hab
  simp only [sites, hA, hB, hQ, residualSites]
  rw [ht]
  ac_rfl

theorem prefix_site_lower {n : ℕ} {α : Weight n} (hα : Antitone α) {B : ℕ}
    (hB : B ∈ prefixSites α (zeroLength α)) : 2 * zeroLength α + 3 ≤ B := by
  unfold prefixSites SectionFour.segmentMultiset at hB
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hB
  let j : Fin n := ⟨i.val, by have := i.isLt; omega⟩
  have hi := i.isLt
  have hp : 1 ≤ α j := by
    have h := zero_iff_tail hα j
    dsimp only [j] at h ⊢
    omega
  change 2 * zeroLength α + 3 ≤ α ⟨0 + i.val, _⟩ + 2 * (n - (0 + i.val))
  have he : (⟨0 + i.val, by have := i.isLt; omega⟩ : Fin n) = j := Fin.ext (Nat.zero_add _)
  rw [he]
  omega

theorem cutoff_prefix_site_lower {q : ℕ} {β : Weight q} (hβ : Antitone β) (a : ℕ) {B : ℕ}
    (hB : B ∈ prefixSites β (retainedRank β a)) : 2 * a + 2 ≤ B := by
  unfold prefixSites SectionFour.segmentMultiset at hB
  simp only [Nat.zero_add] at hB
  obtain ⟨i, _, hiB⟩ := Multiset.mem_map.mp hB
  let j : Fin q := i.castLE (Nat.sub_le q (retainedRank β a))
  have he : site β j = B := hiB
  rw [← he]
  apply Nat.le_of_not_lt
  intro hx
  exact Nat.not_le_of_lt i.isLt ((retained_iff_tail hβ a j).mp hx)

/-- Every discarded site lies strictly above the original residual cutoff. -/
theorem original_exterior_lower {p q : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β) {B : ℕ}
    (hB : B ∈ prefixSites α (zeroLength α) + prefixSites β (retainedRank β (zeroLength α))) :
    2 * zeroLength α + 2 ≤ B := by
  rcases Multiset.mem_add.mp hB with h | h
  · have := prefix_site_lower hα h; omega
  · exact cutoff_prefix_site_lower hβ _ h

theorem positive_positions_bound {q s b a : ℕ} (β : Weight q) (hs : s ≤ q) (hb : b ≤ s)
    (hcut : ∀ j : Fin q, q - s ≤ j.val → site β j < 2 * a + 2) (i : Fin (s - b)) :
    i.val + 1 + β (positiveIndex hs hb i) / 2 ≤ a - b := by
  have hi := i.isLt
  have hc := hcut (positiveIndex hs hb i) (by dsimp [positiveIndex]; omega)
  rw [(positive_site_parameters β hs hb).1 i] at hc
  dsimp only at hc
  omega

end ClassicalFPP.SectionFive
