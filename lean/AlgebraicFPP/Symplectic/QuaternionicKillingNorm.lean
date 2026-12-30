import AlgebraicFPP.Symplectic.KillingNormOfAxes
import AlgebraicFPP.QuaternionicBasisMatrices

/-! The ambient Killing norm for both rows of the compact quaternionic Cartan. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.SectionFour
open scoped TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 810000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "T" => originalQuaternionicCompactCartan p q
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "E" => quaternionicSymplecticComplexification ε hε
local notation "Idx" => Fin p ⊕ Fin q
local notation "D" => originalQuaternionicCompactWeightData p q

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ G := isKilling_complexification


local notation "B" => originalQuaternionicCompactCartanBasis p q

/-- The common scalar on the two compact factors is determined by the
ambient Lie algebra. This is the norm used in the lowest-type definition. -/
theorem quaternionicCompact_hasKillingNorm : (D).HasKillingNorm :=
  CompactWeightData.hasKillingNorm_of_symplectic_axes (D) (B)
    (inferInstanceAs (LinearOrder (Fin p ⊕ₗ Fin q))) (E)
    (CompactWeightData.quaternionic_basis_matrix p q)
    (originalQuaternionicCompactCartanBasis_imaginary_compact p q)
    (fun μ ↦ originalQuaternionicCompactCoordinateForm_apply p q μ μ)

end ClassicalFPP.SectionFive
