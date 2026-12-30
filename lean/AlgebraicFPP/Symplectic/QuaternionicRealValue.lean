import ClassicalFPP.SectionFiveQuaternionicComplexification

/-! The value of the complexification on the real Lie algebra. -/
noncomputable section
open LieAlgebra
open scoped TensorProduct
set_option autoImplicit false

namespace ClassicalFPP.SectionFive
attribute [local instance 100] LieRing.ofAssociativeRing

theorem quaternionicSymplecticComplexification_real {I : Type*} [Fintype I] [DecidableEq I]
    (ε : I → ℝ) (he : ∀ i, ε i * ε i = 1) (X : quaternionicSymplecticRealLie ε) :
    quaternionicSymplecticComplexification ε he ((1 : ℂ) ⊗ₜ[ℝ] X) = X.val :=
  (quaternionicSymplecticComplexificationMap_tmul ε 1 X).trans (one_smul ℂ X.val)

end ClassicalFPP.SectionFive
