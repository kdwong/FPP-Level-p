import AlgebraicFPP.Symplectic.SiegelBlockCentre
import ClassicalFPP.SectionFourUnitaryBlockContent
import ClassicalFPP.SectionFiveQuaternionicCompactNorm
import ClassicalFPP.SectionFiveQuaternionicContentGrading

/-! The two content readings of the same lowest compact type. -/

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace ClassicalFPP.SectionFive

namespace SiegelBlocks

open ClassicalFPP.SectionFour Rows

variable {p q : ℕ} (α : Weight p) (β : Weight q)
  {d : UnitaryBlockDatum p q} (hd : d.IsValid)
  (he : d.lowestWeight = quaternionicUnitaryWeight α β)

include he in
private theorem site_content (x : ℕ) :
    unitarySiteContent (unitaryShiftedSites d.lowestWeight) x = content (sites α β) x := by
  rw [he, quaternionicUnitaryWeight_shiftedSites]
  unfold unitarySiteContent content
  rw [Multiset.count_map_eq_count' _ _ Nat.cast_injective]
  simp only [Multiset.filter_map, Function.comp_def, Nat.cast_lt, Multiset.card_map]

include hd he

theorem top_site (i : Fin p) :
    atRow α β i = label d (offset p q) (d.topBlock i) := by
  unfold atRow label offset
  rw [← site_content α β he,← unitaryDatum_topSite_content d hd i,he]
  congr 1
  dsimp [unitaryTopSite, quaternionicUnitaryWeight]
  linear_combination -(folded_sites α i)

theorem bottom_site (j : Fin q) :
    atRow β α j = label d (offset p q) (d.bottomBlock j) := by
  unfold atRow label offset
  rw [swap α β, ← site_content α β he,← unitaryDatum_bottomSite_content d hd j,he]
  congr 1
  dsimp [unitaryBottomSite, quaternionicUnitaryWeight]
  linear_combination -(folded_sites β j)

theorem coordinate (i : Fin p ⊕ Fin q) :
    quaternionicContentCoordinates α β i =
      label d (offset p q) (Sum.elim d.topBlock d.bottomBlock i) := by
  cases i with
  | inl i => exact top_site α β hd he i
  | inr j => simpa only [atRow,swap α β,quaternionicContentCoordinates,Sum.elim_inr] using
      bottom_site α β hd he j

theorem block_rows :
    (cartan d hd (offset p q)).Rows (quaternionicContentCoordinates α β) :=
  rows d hd _ (fun i ↦ coordinate α β hd he (.inl i)) (fun j ↦ coordinate α β hd he (.inr j))

theorem factor_centre (k : Fin d.length) :
    Rows.centre α β (label d (offset p q) k) = d.leviContent k - ((p : ℝ) + q + 1) :=
  centre α β d hd (top_site α β hd he) (bottom_site α β hd he) k

end SiegelBlocks
end ClassicalFPP.SectionFive
