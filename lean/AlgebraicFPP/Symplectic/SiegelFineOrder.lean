import AlgebraicFPP.Symplectic.SiegelBlockSites
import ClassicalFPP.SectionFourUnitaryDatumTranslation

/-! The order of the fine content blocks is invariant under a determinant shift. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive.SiegelBlocks
open SectionFour

variable {p q : ℕ} {α : Weight p} {β : Weight q} {d : UnitaryBlockDatum p q} {t : ℤ}
  (hd : d.IsValid) (hw : d.lowestWeight = translateUnitaryWeight (quaternionicUnitaryWeight α β) t)

local notation "Idx" => Fin p ⊕ Fin q
local notation "L" => quaternionicContentCoordinates α β
local notation "b" => Sum.elim d.topBlock d.bottomBlock

include hd hw

theorem fine_lt (i j : Idx) : (L) i < (L) j ↔ (b) i < (b) j := by
  let D := translateUnitaryDatum d (-t)
  have hv : D.IsValid := (translateUnitaryDatum_valid_iff d _).mpr hd
  have he : D.lowestWeight = quaternionicUnitaryWeight α β := by
    unfold D
    rw [translateUnitaryDatum_lowestWeight,hw,translateUnitaryWeight_add,
      add_neg_cancel,translateUnitaryWeight_zero]
  rw [coordinate α β hv he,coordinate α β hv he]
  exact (label_strictMono D hv (offset p q)).lt_iff_lt

theorem fine_eq (i j : Idx) : (L) i = (L) j ↔ (b) i = (b) j := by
  simp only [le_antisymm_iff,← not_lt,fine_lt hd hw]

end ClassicalFPP.SectionFive.SiegelBlocks
