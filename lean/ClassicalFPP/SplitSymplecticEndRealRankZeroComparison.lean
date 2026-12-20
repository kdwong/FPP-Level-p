import ClassicalFPP.SplitSymplecticEndRealLeviInducingSection
import ClassicalFPP.SplitSymplecticEndRankOnePrincipalSeries

/-! Comparison of the general real Levi inducing representation with the
original rank-one principal series in complementary rank zero. -/

noncomputable section

open Matrix Representation Langlands.RealCoveringGroups
set_option autoImplicit false

namespace ClassicalFPP.SplitSymplecticEnd

/-- At complementary rank zero, the general signed, root-normalized inducing
representation is the previously constructed original rank-one inducing
representation. -/
theorem realEndOriginalNormalizedInducing_rankZero_eq (x : ℂ) :
    realEndOriginalNormalizedInducing 0
        (Representation.trivial ℂ (symplecticGroup (Fin 0) ℝ) ℂ) x =
      rankOneOriginalInducingRepresentation x := by
  ext p
  rw [realEndOriginalNormalizedInducing_scalar,
    rankOneOriginalInducingRepresentation_apply,
    realLineParameterCharacter_apply]
  simp [realLineCharacter]

end ClassicalFPP.SplitSymplecticEnd
