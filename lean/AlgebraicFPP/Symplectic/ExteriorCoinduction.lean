import ClassicalFPP.SectionTenProductCoinduction
import SharedGK.Modules.Structure

/-! Rational coinduction for one factor of an algebraic product. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour
open SectionTen
open RationalComodule Representations

variable {A B I g h : Type} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [CommRing I] [HopfAlgebra ℝ I]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℂ h]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [P.pairCoordinates.Presentation] 
  (S : GKCoordinates (ℂ ⊗[ℝ] B) h) [D : S.Presentation]
  (Q : ProperThetaStableParabolic P (ℂ ⊗[ℝ] I)) [Q.ambientPair.Presentation]

local notation "G" => ℂ ⊗[ℝ] g
local notation "K" => ℂ ⊗[ℝ] (A ⊗[ℝ] B)
local notation "J" => ℂ ⊗[ℝ] (I ⊗[ℝ] B)
local notation "R" => productPairCoordinates P.pairCoordinates S
local notation "T" => productPairCoordinates Q.ambientPair S
local notation "r" => productPairCoordinates_restrictFirst P.pairCoordinates S Q.compactPairRestriction
local notation "p₂" => (⊤ : LieSubalgebra ℂ h)
local notation "pq" => LieHom.range (Q.q.incl.prodMap (LieSubalgebra.incl (p₂)))

open RationalCoinduction
open private ClassicalFPP.BottomLayerCartan.exists_oppositeRadicalRootBasis
  from ClassicalFPP.OppositeRadicalPBWWeights

/-- The opposite radical has strictly negative grading. Thus the rational
part of the coinduced module commutes with tensoring by the second factor. -/
theorem exteriorCoinduction (hJ : AlgebraicPointsSeparate J)
    (Z : Representations.{0} Q.leviPair) (ξ : Module.Dual ℂ Q.C.h)
    (hξ : Q.HasLeviInfinitesimalCharacter Z ξ) (Y : Representations.{0} S) :
    Nonempty (productPairTensor Q.ambientPair S hJ
      (Q.normalizedCoinduced.{0,0,0} Z) Y ≅
      coinduced.{0,0,0} (pq)
        (productParabolicCoefficient Q.q (p₂) Q.parabolicPair (wholePair S)
          hJ (Q.normalizedParabolic Z) (wholeModule S Y))
        (inferInstance : (T).Presentation).preservesBracket) := by
  let Neg := {α : Q.C.h.root // (α.1 Q.grading).re < 0}
  letI : Fintype Neg := Fintype.ofFinite Neg
  letI : LinearOrder Neg := LinearOrder.lift'
    (Fintype.equivFin Neg) (Fintype.equivFin Neg).injective
  obtain ⟨b,hb⟩ := ClassicalFPP.BottomLayerCartan.exists_oppositeRadicalRootBasis (Q := Q)
  obtain ⟨d,hd⟩ := Q.exists_compactLeviTangent_grading (inferInstance : P.pairCoordinates.Presentation).separates
  obtain ⟨s,hs⟩ := normalized_grading_scalar Q Z ξ hξ
  exact exists_productCoinduction_equiv_of_whole_second Q.q (p₂)
    (P := Q.ambientPair) (Q := S)
    (Pp := Q.parabolicPair) (Qq := wholePair S)
    (Q.normalizedParabolic Z) Q.ambient_preservesBracket D.preservesBracket
    hJ (inferInstance : (T).Presentation).preservesBracket
    (inferInstance : Q.ambientPair.Presentation).separates D.separates (whole_adjoint S)
    (whole_inclusion S) top_surjective Y
    Q.isCompl_parabolic_oppositeRadical.symm b (fun α : Neg ↦ α.1.1 Q.grading)
    (LieSubalgebra.inclusion Q.levi_le_parabolic Q.gradingInLevi)
    (fun i ↦ IsKilling.lie_eq_smul_of_mem_rootSpace (hb i) Q.grading)
    (fun i ↦ i.property) d hd s hs

end ClassicalFPP.SectionFour
