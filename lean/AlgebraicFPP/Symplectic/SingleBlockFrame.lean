import AlgebraicFPP.Symplectic.UnitaryWeightBlocks
import AlgebraicFPP.Symplectic.PolarSelection
import AlgebraicFPP.Symplectic.RowSlots

/-! The two compact scalars on one unitary block. Their sum is
twice the centre, and unequal row lengths force equality. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option quotPrecheck false

namespace ClassicalFPP
open SectionFive SectionFive.SiegelBlocks SectionSix

variable {p q : ℕ}

open PolarRestriction

def UnitaryWeight.rowEntry (u : UnitaryWeight p q) (j : Fin p ⊕ Fin q) : ℂ :=
  (Sum.elim u.top u.bottom j : ℝ)

namespace UnitaryBlockDatum
variable {d : UnitaryBlockDatum p q} {a : ℝ}

theorem single_block_entries (hd : d.IsValid) (h : ∀ k, (d.block k).content = a)
    (k : Fin d.length) :
    ∃ t : ℂ, (p ≠ q → t = 0) ∧ ∀ i, d.lowestWeight.rowEntry i =
      (a : ℂ) + if Rows.side i then t else -t := by
  have he (l : Fin d.length) : l = k := hd.2.1.injective ((h l).trans (h k).symm)
  have hn (i j : Fin d.length) : ¬i < j := by rw [he i,he j]; exact lt_irrefl _
  have hr : d.rhoRadical k = 0 := by simp [rhoRadical,hn]
  have hs (u) : d.noncompactShift u k = 0 := by simp [noncompactShift,hn]
  refine ⟨((d.block k).orientationOffset : ℂ),?_,?_⟩
  · intro hne
    have ht : p = (d.block k).topSize := by
      simpa [show ∀ i, d.topBlock i = k from fun i ↦ he _] using hd.2.2.1 k
    have hb : q = (d.block k).bottomSize := by
      simpa [show ∀ i, d.bottomBlock i = k from fun i ↦ he _] using hd.2.2.2.1 k
    have hv := (hd.1 k).2.1
    have hl : (d.block k).topSize ≠ (d.block k).bottomSize := by omega
    cases hk : (d.block k).shape <;> simp [hk,hl,UnitaryBlock.orientationOffset] at hv ⊢
  intro i
  cases i with
  | inl i =>
    change (( ((d.block (d.topBlock i)).content - d.rhoRadical (d.topBlock i) +
      (d.block (d.topBlock i)).orientationOffset + d.noncompactShift true (d.topBlock i) : ℝ) : ℂ)) =
      (a : ℂ) + ((d.block k).orientationOffset : ℂ)
    rw [he (d.topBlock i),hr,hs,h]
    simp
  | inr i =>
    change (( ((d.block (d.bottomBlock i)).content - d.rhoRadical (d.bottomBlock i) -
      (d.block (d.bottomBlock i)).orientationOffset + d.noncompactShift false (d.bottomBlock i) : ℝ) : ℂ)) =
      (a : ℂ) + -((d.block k).orientationOffset : ℂ)
    rw [he (d.bottomBlock i),hr,hs,h]
    simp [sub_eq_add_neg]

variable {I : Type} [Fintype I] (e : I ≃ Fin p ⊕ Fin q)
local notation "s" => Rows.side ∘ e

private theorem side_card (t : Bool) :
    Fintype.card {i // (s) i = t} = if t then p else q := by
  let f (j : Fin p ⊕ Fin q) : ℕ := if Rows.side j = t then 1 else 0
  calc
    _ = ∑ i, f (e i) := by simp only [Fintype.card_subtype,f,Finset.sum_boole,Function.comp_apply,Nat.cast_id]
    _ = ∑ j, f j := e.sum_comp _
    _ = _ := by cases t <;> simp [Fintype.sum_sum_type, f, Rows.side]

theorem single_block_frame (hd : d.IsValid) (h : ∀ k, (d.block k).content = a)
    (k : Fin d.length) :
    let w := d.lowestWeight.rowEntry ∘ e
    (∀ i l, (s) i = (s) l → w i = w l) ∧
    ∃ (R : Frame (s)) (b : Bool), (b = true → ∀ i, R.mate i ≠ i) ∧
      ∀ i, w i + w (R.permutation b i) = 2 * (a : ℂ) := by
  intro w
  obtain ⟨t,ht,hw⟩ := single_block_entries hd h k
  have hw' (i : I) : w i = (a : ℂ) + if (s) i then t else -t := hw _
  constructor
  · intro i l he
    rw [hw',hw',he]
  apply Frame.choose_frame
  · intro i l hne
    rw [hw',hw']
    cases hi : (s) i <;> cases hl : (s) l
    · exact (hne (hi.trans hl.symm)).elim
    · simp <;> ring
    · simp <;> ring
    exact (hne (hi.trans hl.symm)).elim
  intro hne i
  rw [side_card e true,side_card e false] at hne
  simp [hw',ht (by simpa using hne)]

end UnitaryBlockDatum
end ClassicalFPP
