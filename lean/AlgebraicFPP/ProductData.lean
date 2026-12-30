import AlgebraicFPP.ProductReal
import Mathlib.RingTheory.FiniteStability
import ClassicalFPP.ProductCompactWeightData
import ClassicalFPP.ProductComplexKilling
import ClassicalFPP.SectionTenProductRoots

/-! The compact and Cartan data of a nonempty finite product in Corollary 10.2. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 520000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open SectionTen.ProductSystem

theorem product_finite_type (A B : Type) [CommRing A] [HopfAlgebra ℝ A]
    [CommRing B] [HopfAlgebra ℝ B] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
    [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] B)] : Algebra.FiniteType ℂ (ℂ ⊗[ℝ] (A ⊗[ℝ] B)) := by
  letI : Algebra.FiniteType ℂ ((ℂ ⊗[ℝ] A) ⊗[ℂ] (ℂ ⊗[ℝ] B)) :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)) inferInstance
  exact Algebra.FiniteType.of_surjective (productCoordinateTensorEquiv A B).toAlgHom
    (productCoordinateTensorEquiv A B).surjective

/-- Data for one factor. The two choices of positive roots determine the lowest
compact types and the inequalities on the real infinitesimal character. -/
structure ProductFactor where
  A : Type
  [ring : CommRing A]
  [hopf : HopfAlgebra ℝ A]
  [finite : Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
  g : Type
  [lie : LieRing g]
  [real : LieAlgebra ℝ g]
  [dimension : FiniteDimensional ℝ g]
  [semisimple : IsSemisimple ℝ g]
  [killing : IsKilling ℂ (ℂ ⊗[ℝ] g)]
  P : CartanPair A g
  D : CompactWeightData P
  C : PositiveCartan (ℂ ⊗[ℝ] g)
  K : CompactRealization A
  [countable : SecondCountableTopology K.K]
  adjoint : P.AdjointDefinedOverReal

namespace ProductFactor
attribute [instance] ring hopf finite lie real dimension semisimple killing countable

variable (F G : ProductFactor)

/-- The Killing form of the complexification of the real product is nondegenerate. -/
theorem product_killing : IsKilling ℂ (ℂ ⊗[ℝ] (F.g × G.g)) := by
  letI : IsKilling ℂ ((ℂ ⊗[ℝ] F.g) × (ℂ ⊗[ℝ] G.g)) := isKilling_complexProd
  exact (productComplexificationLieEquiv F.g G.g).symm.isKilling

/-- The relative scales of the two compact weight forms may be chosen independently. -/
def product {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ProductFactor := by
  letI := product_killing F G
  letI := product_finite_type F.A G.A
  exact {
    A := F.A ⊗[ℝ] G.A
    g := F.g × G.g
    P := productCartanPair F.P G.P
    D := productCompactWeightData F.D G.D ha hb
    C := positive (productComplexificationLieEquiv F.g G.g) F.C G.C
    K := F.K.product G.K
    countable := inferInstanceAs (SecondCountableTopology (F.K.K × G.K.K))
    adjoint := F.K.product_adjoint_real G.K F.adjoint G.adjoint }

/-- The products are associated to the right. Each factor retains its given weight form. -/
def finiteProduct : ProductFactor → List ProductFactor → ProductFactor
  | M, [] => M
  | M, N :: rest => M.product (finiteProduct N rest) (one_pos : (0 : ℝ) < 1) one_pos

end ProductFactor
end ClassicalFPP.ABPTV
