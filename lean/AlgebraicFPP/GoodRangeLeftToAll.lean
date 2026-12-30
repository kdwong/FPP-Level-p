import SharedGK.Modules.Basic
import AlgebraicFPP.GoodRangePresentation
import AlgebraicFPP.ClassicalLeftInduction
import AlgebraicFPP.GoodRangeAllPairs
import AlgebraicFPP.ReductiveLevis

noncomputable section
open LieAlgebra Matrix Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 680000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The left good-range theorem on the actual compact real forms suffices
for every compact Levi occurring in the family calculations. -/
theorem LeftGoodRangeTheorem.all_pairs (h : LeftGoodRangeTheorem) :
    GoodRangeAllPairs := by
  intro g _ _ _ _ _ A _ _ _ P K hr hk B _ _ Q T
  let ha := K.linearlyReductive
  letI := ambientPresentation P ha
  let hb := K.reductiveLevis hr Q
  exact goodRange_of_presentation Q (restrictedPresentation Q hb)
    ((leftGoodRangeIrreducibility_iff ha).mp (h P K hr hk) Q hb)

end ClassicalFPP.ABPTV
