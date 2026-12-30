import AlgebraicFPP.InductionProduct
import AlgebraicFPP.ProductFirstSubquotient
import AlgebraicFPP.SubquotientTransport

/-! Restriction of an induced subquotient to a reductive factor. -/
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

/-- A simple first factor of a subquotient induced on the product
occurs as a subquotient of the prescribed induction on the first pair. -/
theorem exterior_first (hK : AlgebraicPointsSeparate K) (hJ : AlgebraicPointsSeparate J)
    (hk : ∀ z : ℂ ⊗[ℝ] A, z*z = z → z = 0 ∨ z = 1)
    (U : Representations.{0} I.parabolicPair) (Y : Representations.{0} S)
    (a : I.NegativeGrading) (ha : a.Scalar U) (hY : HasFiniteMultiplicities Y.coaction) (n : ℕ)
    (X : Representations.{0} P) (V : Representations.{0} S)
    (hX : X.IsIrreducible) (hV : Nontrivial V.V)
    (hs : Representations.IsSubquotient (productPairTensor P S hK X V)
      ((I.exterior S hc).induced n (I.exteriorCoefficient S hc hJ U Y))) :
    Representations.IsSubquotient X (I.induced n U) := by
  obtain ⟨d⟩ := I.exterior_induced S hc hK hJ U Y a ha hY n
  obtain ⟨N,i,q,hi,hq⟩ := hs
  refine first_of_exterior_subquotient (P := P) (S := S) hK hk X (I.induced n U) V Y hX hV ?_
  exact ⟨N,i ≫ d.inv,q,(injective_of_mono d.inv).comp hi,hq⟩

end InductionStage

end ClassicalFPP
