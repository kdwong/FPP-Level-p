import ClassicalFPP.RootGradingTransportComplex
import ClassicalFPP.SectionFiveQuaternionicRootSpaceTransport
import ClassicalFPP.SectionFiveQuaternionicGradedLevi

/-! Root-algebra descriptions of the original quaternionic grading. -/

noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "h" => minusculeCartan (I := I)
variable (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1)
local notation "E" => quaternionicSymplecticComplexification ε hε
local notation "h₀" => quaternionicFullCartan ε hε

theorem quaternionicGradedParabolic_eq_fullRoot (a : I → ℝ) :
    quaternionicGradedParabolic ε hε a =
      nonnegativeRootSubalgebra h₀ (quaternionicFullCartanParameter ε hε a) := by
  have ht := nonnegativeRootSubalgebra_comap_of_complex_lieEquiv
    (E) h₀ h (quaternionicFullCartan_map ε hε)
      (quaternionicFullCartanParameter ε hε a)
  rw [show (E).ofSubalgebras h₀ h (quaternionicFullCartan_map ε hε) =
      quaternionicFullCartanEquiv ε hε from rfl,
    quaternionicFullCartanEquiv_parameter] at ht
  exact ht.symm

theorem quaternionicGradedLevi_eq_fullZeroRoot (a : I → ℝ) :
    quaternionicGradedLevi ε hε a =
      zeroRealRootSubalgebra h₀ (quaternionicFullCartanParameter ε hε a) := by
  have ht := zeroRealRootSubalgebra_comap_of_complex_lieEquiv
    (E) h₀ h (quaternionicFullCartan_map ε hε)
      (quaternionicFullCartanParameter ε hε a)
  rw [show (E).ofSubalgebras h₀ h (quaternionicFullCartan_map ε hε) =
      quaternionicFullCartanEquiv ε hε from rfl,
    quaternionicFullCartanEquiv_parameter] at ht
  exact ht.symm

theorem quaternionicGradedRadical_eq_fullPositiveRoot (a : I → ℝ) :
    quaternionicGradedRadical ε hε a =
      positiveRootSubalgebra h₀ (quaternionicFullCartanParameter ε hε a) := by
  have ht := positiveRootSubalgebra_comap_of_complex_lieEquiv
    (E) h₀ h (quaternionicFullCartan_map ε hε)
      (quaternionicFullCartanParameter ε hε a)
  rw [show (E).ofSubalgebras h₀ h (quaternionicFullCartan_map ε hε) =
      quaternionicFullCartanEquiv ε hε from rfl,
    quaternionicFullCartanEquiv_parameter] at ht
  exact ht.symm

end ClassicalFPP.SectionFive
