import AlgebraicFPP.UnitarySlotLabels
import AlgebraicFPP.Symplectic.SiegelBlockSpectrum

/-! Signed exponent multiplicities at each compact centre. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 760000
namespace ClassicalFPP
namespace UnitaryBlockDatum
variable {p q : ℕ} {I : Type} [Fintype I] (B : UnitaryBlockDatum p q) (s : ℝ)
  (c v : I → ℝ)

open SectionSix SectionFive.SiegelBlocks

namespace SlotLabels
variable {B s c v} (L : B.SlotLabels s c v)

include L in
/-- The split labelling recovers all multiplicities, including zeros
from both matched and unmatched coordinates. -/
theorem spectrum (hB : B.IsValid) (k : Fin B.length) :
    BlockSpectrum c v (B.block k) s := by
  intro f
  have he := one_block B hB s (fun z ↦ f z.2) k
  dsimp only [splitLabel] at he
  rw [L.sum_at_content hB,he,Finset.sum_add_distrib]
  split_ifs <;> omega

end SlotLabels

end UnitaryBlockDatum
end ClassicalFPP
