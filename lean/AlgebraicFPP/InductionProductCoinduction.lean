import AlgebraicFPP.InductionStageProduct
import AlgebraicFPP.ParabolicNegativeGrading
import ClassicalFPP.RationalCoinductionProductComparison

/-! Exterior coinduction for reductive first factors. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace InductionStage
open RationalComodule Representations SectionTen RationalCoinduction

variable {A B D g h : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [CommRing D] [HopfAlgebra ℝ D] [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation]
  (I : InductionStage P (ℂ ⊗[ℝ] D))
  (S : GKCoordinates (ℂ ⊗[ℝ] B) h) [W : S.Presentation]
  (hc : ∀ z : ℂ ⊗[ℝ] (D ⊗[ℝ] B), z*z = z → z = 0 ∨ z = 1)

local notation "K" => ℂ ⊗[ℝ] (A ⊗[ℝ] B)
local notation "J" => ℂ ⊗[ℝ] (D ⊗[ℝ] B)
local notation "p₂" => (⊤ : LieSubalgebra ℂ h)
local notation "pq" => LieHom.range (I.parabolic.incl.prodMap (LieSubalgebra.incl (p₂)))
local notation "PP" => productPairCoordinates P S
local notation "TT" => productPairCoordinates I.ambientPair S
local notation "QQ" => productParabolicPair I.parabolic (p₂) I.parabolicPair (wholePair S)

/-- Rational coinduction commutes with the exterior tensor product
by the second module. Negativity and the scalar grading on the first
coefficient ensure finite support in the opposite radical. -/
theorem exterior_coinduction (hJ : AlgebraicPointsSeparate J)
    (U : Representations.{0} I.parabolicPair) (Y : Representations.{0} S)
    (a : I.NegativeGrading) (ha : a.Scalar U) :
    Nonempty (productPairTensor I.ambientPair S hJ (I.coinduction.obj U) Y ≅
      (I.exterior S hc).coinduction.obj (I.exteriorCoefficient S hc hJ U Y)) := by
  obtain ⟨t,ht⟩ := ha
  letI : Fintype a.index := Fintype.ofFinite _
  letI : LinearOrder a.index := LinearOrder.lift'
    (Fintype.equivFin a.index) (Fintype.equivFin a.index).injective
  exact exists_productCoinduction_equiv_of_whole_second I.parabolic (p₂)
    (P := I.ambientPair) (Q := S) (Pp := I.parabolicPair) (Qq := wholePair S) U
    I.ambientPresentation.preservesBracket W.preservesBracket hJ
    (inferInstance : (TT).Presentation).preservesBracket I.ambientPresentation.separates
    W.separates (whole_adjoint S) (whole_inclusion S) top_surjective Y
    a.disjoint a.basis a.weight a.grading a.eigen a.negative a.tangent a.compact t ht

end InductionStage

end ClassicalFPP
