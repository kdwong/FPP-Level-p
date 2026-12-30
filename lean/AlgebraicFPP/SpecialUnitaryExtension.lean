import SharedGK.Modules.Basic
import AlgebraicFPP.SpecialUnitaryFirstLevel
import AlgebraicFPP.UnitaryRealStructure
import AlgebraicFPP.UnitaryStandardSignature
import AlgebraicFPP.PresentedColumnInvolution
import AlgebraicFPP.UnitaryLieForm
import AlgebraicFPP.UnitaryColumnImage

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

/-- The assertion of Wong for the unitary group in the scalar degrees
occurring in the restriction to its special unitary subgroup. -/
def UnitaryDegreeAssertion : Prop :=
  ∀ E : DeterminantPair (F) (Q) (Fintype.card I),
    (∀ k t, unitaryColumns p q (E.q (k,t)) = (t : ℂ) • ρ k) →
    (∀ X, E.p X = M.traceProjection (unitaryLieCoordinates p q X)) →
    (∀ X, E.d X = traceCharacter (unitaryLieCoordinates p q X)) →
    FirstLevelInDegrees (realPointsIn (R).pointsEquiv) K.linearlyReductive E D C

/-- Restriction from the standard unitary group with the prescribed signature. -/
theorem special_unitary_firstLevel
    (hM : ∀ x, M.φ (complexificationConjugation g₀ x) =
      -(unitarySignatureMatrix p q * (M.φ x).conjTranspose * unitarySignatureMatrix p q))
    (hρ : IsGKModule (F) ρ (columns M.φ))
    (hr : ClosedColumns (F).group ρ)
    (hi : ∀ X, (∃ k, ρ k = X) ↔ (∃ b : UnitaryCompactMatrixGroup p q,
      unitaryBlockDiagonal b.1.val b.2.val = arrayOf X) ∧ LinearMap.det X = 1)
    (hu : ∀ k, arrayOf (ρ (realPointsIn (T).pointsEquiv k)) ∈
      unitary (Matrix I I ℂ))
    (hw : UnitaryDegreeAssertion K (p := p) (q := q) M ρ D C) :
    FirstLevelAssertion K.linearlyReductive D C := by
  have hreal (x) : M.φ (complexificationConjugation g₀ x) =
      unitarySignatureConjugation (realDiagonal p q) (M.φ x) := by
    change _ = -(realDiagonal p q).map (algebraMap ℝ ℂ) * star (M.φ x) *
      (realDiagonal p q).map (algebraMap ℝ ℂ)
    rw [realDiagonal_complex, neg_mul, neg_mul]
    exact hM x
  refine firstLevel_of_unitary_columns («Q» := (Q)) (realPointsIn (R).pointsEquiv)
    K.linearlyReductive M (unitaryLieCoordinates p q) D C (realDiagonal p q)
    (realDiagonal_square p q) hreal
    (unitaryPair_real p q _ (realDiagonal_star p q) (realDiagonal_square p q))
    hρ (unitaryPair_columns p q _ (realDiagonal_star p q) (realDiagonal_square p q))
    hr (unitaryColumns_closed p q) ?_ (unitaryColumns_scalars p q)
    (compactSigma (R).pointsEquiv) (compactSigma_real _)
    (unitaryColumns_conjugation p q)
    (compact_conjugation_of_closed (T) ρ K hr hu) hw
  intro X
  rw [hi,unitaryColumns_image]

end ABPTV.ScalarCircle
end ClassicalFPP
