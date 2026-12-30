import AlgebraicFPP.Symplectic.OrdinaryPrincipalEvaluation
import ClassicalFPP.SectionFourMovingSignEvaluation
import ClassicalFPP.RationalCompactGKModule

/-! Compact reciprocity for the actual minimal real symplectic parabolic. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

/-- For the actual minimal real parabolic, evaluation at the identity
identifies every compact multiplicity space with the space of maps from
the compact type to the prescribed finite Cartan representation. -/
abbrev zeroPrincipal_exists_evaluationEquiv {V : Type} [AddCommGroup V] [Module ℂ V]
    {n : ℕ}
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] (compactSymplecticCoordinateAlgebra n : Type)) V)
    (Z : Representations (zeroSignCartanPair n)) (ν : Module.Dual ℂ (Fin n → ℂ)) :=
  (originalSymplecticCartanPair n).ordinary_principal_evaluation (M := zeroSignCartanPair n)
    (originalZeroFinePrincipalData n).induction (originalZeroFinePrincipalData n).split
    Z (zeroSignRestriction n) rfl (compactCoordinateAlgebraicPointsSeparate n)
    zeroSplitParabolic_tangent_sum zeroSplitParabolic_tangent_disjoint c ν

end ClassicalFPP.SectionFour
