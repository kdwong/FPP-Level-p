import ClassicalFPP.SectionEightIntervalSpectrum
import ClassicalFPP.SectionFourUnitaryBlockSites
import ClassicalFPP.SectionSixPermittedDirections

/-! Positive fundamental chains in the folded rows. -/
noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace ClassicalFPP.SectionEight
open SectionSix UnitaryBlockDatum
open SectionFour
variable {I : Type} [Fintype I] {S : Sites I} {p q : ℕ}
  {B : UnitaryBlockDatum p q} {s : ℝ} {d : ℕ} {t : ℤ}

/-- The two rows of a maximal chain of positive contents. The common
translation of the shifted sites is independent of the choice of row. -/
structure Rows (S : Sites I) (B : UnitaryBlockDatum p q) (s : ℝ) where
  top : Fin p → I
  bottom : Fin q → I
  plus : ∀ i, 0 < S.val (top i)
  minus : ∀ j, S.val (bottom j) < 0
  shift : ℝ
  top_site : ∀ i, (S.radius (top i) : ℝ) / 2 = unitaryTopSite B.lowestWeight i + shift
  bottom_site : ∀ j, (S.radius (bottom j) : ℝ) / 2 = unitaryBottomSite B.lowestWeight j + shift
  top_content : ∀ i, S.content (top i) = (B.block (B.topBlock i)).content - s
  bottom_content : ∀ j, S.content (bottom j) = (B.block (B.bottomBlock j)).content - s
  maximal_top : ∀ i k, 0 < S.val k → |S.content (top i) - S.content k| ≤ 1 → k ∈ Set.range top
  maximal_bottom : ∀ j k, S.val k < 0 → |S.content (bottom j) - S.content k| ≤ 1 → k ∈ Set.range bottom

namespace Rows
variable (R : Rows S B s)

theorem distinct (i j) : R.top i ≠ R.bottom j := by
  intro he
  have := R.plus i
  rw [he] at this
  exact this.asymm (R.minus j)

include R in
theorem block_mem (hd : B.IsValid) (k : Fin B.length) :
    ∃ i, S.val i ≠ 0 ∧ S.content i = (B.block k).content - s := by
  have h := (hd.1 k).1
  rw [← hd.2.2.1, ← hd.2.2.2.1] at h
  rcases Nat.add_pos_iff_pos_or_pos.mp h with h | h
  · obtain ⟨i,hi⟩ := Finset.card_pos.mp h
    exact ⟨_, (R.plus i).ne', by rw [R.top_content,(Finset.mem_filter.mp hi).2]⟩
  obtain ⟨j,hj⟩ := Finset.card_pos.mp h
  exact ⟨_, (R.minus j).ne, by rw [R.bottom_content,(Finset.mem_filter.mp hj).2]⟩

include R in
theorem positive (hd : B.IsValid) (k : Fin B.length) : s < (B.block k).content := by
  obtain ⟨i,hi,hc⟩ := R.block_mem hd k
  have h := lt_of_le_of_ne (S.nonnegative i) (Ne.symm (mt (S.content_zero_iff i).mp hi))
  exact sub_pos.mp (hc ▸ h)

/-- In a balanced block the ordinally corresponding sites in the two
rows differ by twice the orientation adjustment, in ordinary units. -/
theorem mate (hd : B.IsValid) (k : Fin B.length)
    (he : (B.block k).topSize = (B.block k).bottomSize)
    (r : Bool) (x : I)
    (hx : if r then ∃ i, B.topBlock i = k ∧ R.top i = x
               else ∃ j, B.bottomBlock j = k ∧ R.bottom j = x) :
    ∃ i j, (if r then R.top i else R.bottom j) = x ∧
      (S.radius (R.top i) : ℝ) - S.radius (R.bottom j) = 4 * (B.block k).orientationOffset := by
  have aux (u : Fin (B.block k).topSize) (v : Fin (B.block k).bottomSize)
      (hu : u.val = v.val) :
      let i := Finset.orderEmbOfFin _ (hd.2.2.1 k) u
      let j := Finset.orderEmbOfFin _ (hd.2.2.2.1 k) v
      (S.radius (R.top i) : ℝ) - S.radius (R.bottom j) = 4 * (B.block k).orientationOffset := by
    have h₁ := R.top_site (Finset.orderEmbOfFin _ (hd.2.2.1 k) u)
    have h₂ := R.bottom_site (Finset.orderEmbOfFin _ (hd.2.2.2.1 k) v)
    erw [unitaryDatum_top_progression B hd] at h₁
    erw [unitaryDatum_bottom_progression B hd] at h₂
    unfold unitaryBlockTopProgression at h₁
    unfold unitaryBlockBottomProgression at h₂
    rw [hu] at h₁
    have he' : ((B.block k).topSize : ℝ) = (B.block k).bottomSize := by exact_mod_cast he
    dsimp only
    linarith
  cases r
  · obtain ⟨j,hj,rfl⟩ := hx
    have hm : j ∈ Finset.univ.filter (fun z ↦ B.bottomBlock z = k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
    rw [← Finset.map_orderEmbOfFin_univ _ (hd.2.2.2.1 k)] at hm
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hm
    exact ⟨_,_,rfl,aux (Fin.cast he.symm v) v rfl⟩
  obtain ⟨i,hi,rfl⟩ := hx
  have hm : i ∈ Finset.univ.filter (fun z ↦ B.topBlock z = k) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
  rw [← Finset.map_orderEmbOfFin_univ _ (hd.2.2.1 k)] at hm
  obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hm
  exact ⟨_,_,rfl,aux u (Fin.cast he u) rfl⟩

end Rows
end ClassicalFPP.SectionEight
