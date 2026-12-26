import ClassicalFPP.SectionFiveQuaternionicFactorRegular
import ClassicalFPP.SectionFiveQuaternionicCompactCoordinateReflection
import ClassicalFPP.CartanNoncompactCoaction

/-! Compact weight data for the original quaternionic symplectic Cartan pair. -/

noncomputable section
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "T" => originalQuaternionicCompactCartan p q

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification
private local instance : IsKilling ℂ (P).k :=
  originalQuaternionicCompact_isKilling p q

/-- Compact weight data for the original quaternionic symplectic Cartan
pair, including both symplectic factors and the actual noncompact adjoint
coaction. The positive element selects the standard positive algebra in
each factor, and the weight form is the standard coordinate Hermitian form. -/
def originalQuaternionicCompactWeightData : CompactWeightData P where
  «h» := T
  positiveElement := originalQuaternionicStandardPositiveElement p q
  regular := originalQuaternionicStandardPositiveElement_regular p q
  coroot := originalQuaternionicCompactCoroot p q
  coroot_normalized := originalQuaternionicCompactCoroot_normalized p q
  coroot_bracket := originalQuaternionicCompactCoroot_bracket p q
  weightForm := originalQuaternionicCompactCoordinateForm p q
  symmetric := originalQuaternionicCompactCoordinateForm_symmetric p q
  positive := originalQuaternionicCompactCoordinateForm_positive p q
  reflection_invariant := originalQuaternionicCompactCoordinateForm_reflection_formula p q
  noncompact := (P).noncompactAdjointSubcomodule
    (quaternionicCompactProductAlgebraicPointsSeparate p q)
  noncompact_carrier := rfl

end ClassicalFPP.SectionFive
