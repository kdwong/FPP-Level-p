import SharedGK.Modules.Basic
import AlgebraicFPP.SpecialUnitaryExtension
import AlgebraicFPP.LinearFormDefiningAction

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

open CategoryTheory LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
namespace ABPTV.ScalarCircle

open Langlands.LinearAlgebraicGroups SectionSix SectionNine MatrixRealization
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  {P : CartanPair A₀ g₀} (K : CompactRealization A₀)
  {p q : ℕ} [NeZero (p+q)]
  (M : MatrixRealization (ℂ ⊗[ℝ] g₀) (Fin (p+q)))
  (ρ : Representation ℂ (Points (ℂ ⊗[ℝ] A₀)) (Fin (p+q) → ℂ))
  (D : CompactWeightData P) (C : PositiveCartan (ℂ ⊗[ℝ] g₀))
local notation "R" => compactUnitaryMatrixPresentation p q
local notation "F" => ambient P K.linearlyReductive
local notation "T" => ambientPresentation P K.linearlyReductive
local notation "I" => Fin (p+q)
local notation "Q" => unitaryPair p q (realDiagonal p q) (realDiagonal_star p q)
  (realDiagonal_square p q)

variable {G : Type} [CommRing G] [HopfAlgebra ℝ G]
  [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G)]

/-- The special unitary case of Theorem 1.1 for every real group
with the specified real Lie algebra. -/
theorem theorem11_special_unitary (H : ClassicalLinearRealGroup G)
    (e : AlgebraicGroupLieAlgebra ℝ G ≃ₗ⁅ℝ⁆ g₀)
    (had : P.AdjointDefinedOverReal)
    (hk : ∀ x : ℂ ⊗[ℝ] A₀, x*x = x → x = 0 ∨ x = 1)
    (hD : D.HasKillingNorm)
    (hM : ∀ x, M.φ (complexificationConjugation g₀ x) =
      -(unitarySignatureMatrix p q * (M.φ x).conjTranspose * unitarySignatureMatrix p q))
    (hρ : IsGKModule (F) ρ (columns M.φ))
    (hr : ClosedColumns (F).group ρ)
    (hi : ∀ X, (∃ k, ρ k = X) ↔ (∃ b : UnitaryCompactMatrixGroup p q,
      unitaryBlockDiagonal b.1.val b.2.val = arrayOf X) ∧ LinearMap.det X = 1)
    (hu : ∀ k, arrayOf (ρ (realPointsIn (T).pointsEquiv k)) ∈
      unitary (Matrix I I ℂ))
    (hw : UnitaryDegreeAssertion K (p := p) (q := q) M ρ D C) :
    Theorem11 G H :=
  InvariantDifferentials.theorem11_of_linear_action H e P K had hk M ρ hρ D C hD
    (special_unitary_firstLevel K (p := p) (q := q) M ρ D C hM hρ hr hi hu hw)

end ABPTV.ScalarCircle
end ClassicalFPP
