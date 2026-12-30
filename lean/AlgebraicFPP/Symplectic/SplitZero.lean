import AlgebraicFPP.Symplectic.RankZero
import AlgebraicFPP.Symplectic.SplitPair
import ClassicalFPP.SectionFourOriginalCompactWeightData

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200

namespace ClassicalFPP

namespace SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin 0) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin 0) ℝ) :=
  isKilling_complexification

theorem firstLevel_split_zero
    (J : PositiveCartan (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin 0) ℝ)) :
    ABPTV.FirstLevelAssertion (originalCompact_isLinearlyReductive 0)
      (originalNativeCompactWeightData 0) J := by
  apply ABPTV.firstLevel_of_trivial_lie
  intro v
  apply Subtype.ext
  ext i
  exact isEmptyElim i
end SectionFour

end ClassicalFPP
