import AlgebraicFPP.Symplectic.Scalar
import AlgebraicFPP.HCRealPointHermitianPairForm
import AlgebraicFPP.CompactRealization
import AlgebraicFPP.HCInvariant
import AlgebraicFPP.Coordinates

/-! Preservation of the specified normalization on real compact points. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1480000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  [R : P.pairCoordinates.Presentation]
  {X : HC.{0} R.pair} {μ : CompactType A}
local notation "Y" => inCoordinates R X

/-- A nonzero pairing form on a simple object yields the nondegenerate
Hermitian form required in the signature assertion, with the same
positive isotypic subspace. -/
theorem hermitian_on_of_positive_pair (K : CompactRealization A)
    (hP : P.AdjointDefinedOverReal) (hX : Simple X)
    (F : (Y).InvariantHermitianForm (P.pairCoordinatesConjugation hP))
    (hF : F.toForm ≠ 0)
    (hp : ∀ u : μ.isotypic (Y).coaction, u.val ≠ 0 → 0 < (F.toForm u u).re) :
    ∃ H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ, HermitianOn R X H ∧
      ∀ u : μ.isotypic (Y).coaction, u.val ≠ 0 → 0 < (H u u).re := by
  let G := InvariantHermitianForm.ofPairForm X hP F
  have hn := InvariantHermitianForm.nondegenerate_of_irreducible G
    K.complexPoints K.separating (fun k ↦ (K.point k).ofConv) (fun _ ↦ rfl)
    ((inCoordinates_simple R X).mp hX) hF
  letI : Module ℝ X.obj.V := Module.restrictScalars ℝ ℂ X.obj.V
  letI : IsScalarTower ℝ ℂ X.obj.V := IsScalarTower.restrictScalars ℝ ℂ X.obj.V
  exact ⟨G.toForm,⟨X.obj.isHC_iff.mp X.property,(invariantFormEquiv R X G).property,hn⟩,hp⟩

end ClassicalFPP.ABPTV
