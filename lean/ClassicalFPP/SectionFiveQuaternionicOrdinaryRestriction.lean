import ClassicalFPP.SectionFiveQuaternionicOrdinaryNormalization

/-! The original compact restriction in the normalized ordinary datum. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

variable (s m : ℕ) (d : Fin s → ℝ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "N" => quaternionicResidualOrdinaryNormalizedData s m d
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification

/-- The compact coordinate map in normalized induction is precisely the
restriction to the original compact centralizer of the paired split element. -/
theorem quaternionicResidualOrdinaryNormalizedData_compact_coordinate :
    (N).parabolicData.compact.coordinate =
      (quaternionicLieCentralizerRestriction (s + m) s H).hom := rfl

end ClassicalFPP.SectionFive
