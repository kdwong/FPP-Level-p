import AlgebraicFPP.Symplectic.RankZero
import AlgebraicFPP.Symplectic.QuaternionicPair
import ClassicalFPP.SectionFiveQuaternionicCompactWeightData

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3200

namespace ClassicalFPP

namespace SectionFive
local notation "ε" => signaturePlaneSign (Fin 0) (Fin 0)
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification («L» := quaternionicSymplecticRealLie ε)

theorem firstLevel_quaternionic_zero
    (J : PositiveCartan (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε)) :
    ABPTV.FirstLevelAssertion (quaternionicCompact_isLinearlyReductive 0 0)
      (originalQuaternionicCompactWeightData 0 0) J := by
  apply ABPTV.firstLevel_of_trivial_lie
  intro v
  apply Subtype.ext
  apply Subtype.ext
  ext i
  exact isEmptyElim i

end SectionFive
end ClassicalFPP
