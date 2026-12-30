import AlgebraicFPP.Symplectic.SiegelBlockOrder
import ClassicalFPP.SectionFiveQuaternionicUnitaryWeight

/-! The compact row of the oriented unitary blocks. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFive
namespace SiegelBlocks

open SymplecticSum Rows
variable {p q : ℕ} {α : Weight p} {β : Weight q}

namespace Oriented
variable {d : UnitaryBlockDatum p q} (h : Oriented α β d)
  (ha : Antitone α) (hb : Antitone β)
local notation "x" => label d (offset p q)

include h in
theorem shift_top (k : Fin d.length) :
    d.noncompactShift true k = 2 * (lower (atRow β α) ((x) k) : ℝ) +
      equal (atRow β α) ((x) k) - q := by
  obtain ⟨hu,_,hl⟩ := row_counts _ d.bottomBlock (fun i ↦ (d.block i).bottomSize)
    h.bottom_size _ h.increasing h.bottom k
  simp only [UnitaryBlockDatum.noncompactShift,↓reduceIte,hu,hl]
  ring

include h in
theorem shift_bottom (k : Fin d.length) :
    d.noncompactShift false k = 2 * (lower (atRow α β) ((x) k) : ℝ) +
      equal (atRow α β) ((x) k) - p := by
  obtain ⟨hu,_,hl⟩ := row_counts _ d.topBlock (fun i ↦ (d.block i).topSize)
    h.top_size _ h.increasing h.top k
  simp only [UnitaryBlockDatum.noncompactShift,Bool.false_eq_true,↓reduceIte,hu,hl]
  ring

include ha h in
theorem lowest_top (i : Fin p) :
    d.lowestWeight.top i = (quaternionicUnitaryWeight α β).top i := by
  have he := (h.blocks (d.topBlock i)).orientation (site α i) (mem_pair α β i) (h.top i)
  have hu := shifted_eq ha β i
  rw [shifted,h.top,h.levi_centre,← he] at hu
  change d.leviContent (d.topBlock i) + (d.block (d.topBlock i)).orientationOffset +
    d.noncompactShift true (d.topBlock i) = (α i : ℝ) + p + 1
  rw [h.shift_top]
  linarith only [hu]

include hb h in
theorem lowest_bottom (i : Fin q) :
    d.lowestWeight.bottom i = (quaternionicUnitaryWeight α β).bottom i := by
  have hm := mem_pair β α i
  rw [swap α β] at hm
  have he := (h.blocks (d.bottomBlock i)).orientation (site β i) hm
    ((labels_right α β i).trans (h.bottom i))
  have hu := shifted_eq hb α i
  rw [shifted,h.bottom,centre_swap,h.levi_centre,deviation_swap,← he] at hu
  change d.leviContent (d.bottomBlock i) - (d.block (d.bottomBlock i)).orientationOffset +
    d.noncompactShift false (d.bottomBlock i) = (β i : ℝ) + q + 1
  rw [h.shift_bottom]
  linarith only [hu]

include h ha hb

theorem lowest : d.lowestWeight = quaternionicUnitaryWeight α β := by
  have extWeight (a b : UnitaryWeight p q) (ht : a.top = b.top) (hu : a.bottom = b.bottom) :
      a = b := by
    cases a
    cases b
    simp only [UnitaryWeight.mk.injEq]
    exact ⟨ht,hu⟩
  exact extWeight _ _ (funext (h.lowest_top ha)) (funext (h.lowest_bottom hb))

theorem valid : d.IsValid := by
  refine ⟨fun i ↦ (h.blocks i).valid,?_,h.top_size,h.bottom_size,?_,?_,?_⟩
  · intro i j hij
    exact (sub_lt_sub_iff_right _).mp (h.increasing hij)
  · intro i j hij
    apply h.increasing.le_iff_le.mp
    rw [← h.top,← h.top]
    exact quaternionicContentCoordinates_antitone_left ha hb hij
  · intro i j hij
    apply h.increasing.le_iff_le.mp
    rw [← h.bottom,← h.bottom]
    have e := quaternionicContentCoordinates_antitone_right ha hb hij
    rw [← labels_right α β j,← labels_right α β i]
    exact e
  · rw [h.lowest ha hb]
    exact quaternionicUnitaryWeight_dominant α β ha hb

end Oriented

end SiegelBlocks
end ClassicalFPP.SectionFive
