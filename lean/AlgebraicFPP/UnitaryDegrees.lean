import SharedGK.Modules.Basic
import AlgebraicFPP.SpecialUnitaryTheorem
import AlgebraicFPP.SpecialUnitaryCartanPair
import AlgebraicFPP.SpecialUnitaryColumns

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1020000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

open CategoryTheory LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
namespace ABPTV.ScalarCircle

open Langlands.LinearAlgebraicGroups SectionSix SectionNine MatrixRealization

open CompactFactor
set_option quotPrecheck false

/-- The first-level assertion in the scalar degrees of the unitary
group lying over a special unitary group, as required in §10. -/
def UnitaryDegrees : Prop :=
  ∀ {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
    [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
    {p q : ℕ} [NeZero (p+q)]
    (θ : g ≃ₗ⁅ℝ⁆ g), IsCartanInvolution θ →
    ∀ (M : MatrixRealization (ℂ ⊗[ℝ] g) (Fin (p+q))),
    (∀ x, M.φ (complexificationLieEquiv θ x) =
      unitarySignatureMatrix p q * M.φ x * unitarySignatureMatrix p q) →
    (∀ x, M.φ (complexificationConjugation g x) =
      -(unitarySignatureMatrix p q * (M.φ x).conjTranspose * unitarySignatureMatrix p q)) →
    letI := specialCompact_finite p q
       ∀ (K : CompactRealization (realCoordinate (specialCompact p q))) (P : CartanPair (realCoordinate (specialCompact p q)) g),
       P.theta = θ → P.AdjointDefinedOverReal →
       ∀ (D : CompactWeightData P) (C : PositiveCartan (ℂ ⊗[ℝ] g)),
       D.HasKillingNorm →
       UnitaryDegreeAssertion K (p := p) (q := q) M
         (restrictedColumns p q (ambientPresentation P K.linearlyReductive) (CompactFactor.restriction (specialCompact p q))) D C

end ABPTV.ScalarCircle
end ClassicalFPP
