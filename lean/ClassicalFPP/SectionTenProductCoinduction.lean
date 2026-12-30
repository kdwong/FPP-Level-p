import ClassicalFPP.SectionTenProductZuckerman
import ClassicalFPP.SectionTenFullPair
import ClassicalFPP.RationalCoinductionProductComparison
import ClassicalFPP.CompactLeviTangentDimension
import ClassicalFPP.OppositeRadicalPBWWeights
import ClassicalFPP.OppositeInducedPrimitive

/-! Rational coinduction commutes with exterior tensor product by an unchanged factor. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionTen
open RationalComodule Representations

variable {A B I g h : Type} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [CommRing I] [HopfAlgebra ℝ I]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [P.pairCoordinates.Presentation] (S : CartanPair B h) [S.pairCoordinates.Presentation]
  (Q : ProperThetaStableParabolic P (ℂ ⊗[ℝ] I)) [Q.ambientPair.Presentation]

local notation "G" => ℂ ⊗[ℝ] g
local notation "H" => ℂ ⊗[ℝ] h
local notation "K" => ℂ ⊗[ℝ] (A ⊗[ℝ] B)
local notation "J" => ℂ ⊗[ℝ] (I ⊗[ℝ] B)
local notation "R" => productPairCoordinates P.pairCoordinates S.pairCoordinates
local notation "T" => productPairCoordinates Q.ambientPair S.pairCoordinates
local notation "r" => productPairCoordinates_restrictFirst P.pairCoordinates S.pairCoordinates
  Q.compactPairRestriction


open RationalCoinduction
open private ClassicalFPP.BottomLayerCartan.exists_oppositeRadicalRootBasis
  from ClassicalFPP.OppositeRadicalPBWWeights

local notation "p₂" => (⊤ : LieSubalgebra ℂ H)
local notation "pq" => LieHom.range (Q.q.incl.prodMap (LieSubalgebra.incl (p₂)))

theorem normalized_grading_scalar
    (Z : Representations.{0} Q.leviPair) (ξ : Module.Dual ℂ Q.C.h)
    (hξ : Q.HasLeviInfinitesimalCharacter Z ξ) :
    ∃ c : ℂ, ∀ v, (Q.normalizedParabolic Z).action
      (LieSubalgebra.inclusion Q.levi_le_parabolic Q.gradingInLevi) v = c • v := by
  obtain ⟨p,_,hp⟩ := hξ
  obtain ⟨s,hs⟩ := Q.exists_gradingInLevi_scalar_of_infinitesimalCharacter Z.action _ hp
  refine ⟨s + Q.determinantTrace Q.gradingInLevi,fun v ↦ ?_⟩
  change Q.leviDeterminantTwist Z.action (Q.projection
    (LieSubalgebra.inclusion Q.levi_le_parabolic Q.gradingInLevi)) v = _
  rw [Q.projection_levis,Q.leviDeterminantTwist_apply,hs,add_smul]
  rfl

/-- The opposite radical has strictly negative grading. Thus the rational
part of the coinduced module commutes with tensoring by the second factor. -/
theorem product_coinduction
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
    (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] B))
    (hI : AlgebraicPointsSeparate (ℂ ⊗[ℝ] I)) (hJ : AlgebraicPointsSeparate J)
    (Z : Representations.{0} Q.leviPair) (ξ : Module.Dual ℂ Q.C.h)
    (hξ : Q.HasLeviInfinitesimalCharacter Z ξ) (Y : Representations.{0} S.pairCoordinates) :
    Nonempty (productPairTensor Q.ambientPair S.pairCoordinates hJ
      (Q.normalizedCoinduced.{0,0,0} Z) Y ≅
      coinduced.{0,0,0} (pq)
        (productParabolicCoefficient Q.q (p₂) Q.parabolicPair (wholePair S.pairCoordinates)
          hJ (Q.normalizedParabolic Z) (wholeModule S.pairCoordinates Y))
        (product_bracket S Q)) := by
  let Neg := {α : Q.C.h.root // (α.1 Q.grading).re < 0}
  letI : Fintype Neg := Fintype.ofFinite Neg
  letI : LinearOrder Neg := LinearOrder.lift'
    (Fintype.equivFin Neg) (Fintype.equivFin Neg).injective
  obtain ⟨b,hb⟩ := ClassicalFPP.BottomLayerCartan.exists_oppositeRadicalRootBasis (Q := Q)
  obtain ⟨d,hd⟩ := Q.exists_compactLeviTangent_grading hA
  obtain ⟨s,hs⟩ := normalized_grading_scalar Q Z ξ hξ
  exact exists_productCoinduction_equiv_of_whole_second Q.q (p₂)
    (P := Q.ambientPair) (Q := S.pairCoordinates)
    (Pp := Q.parabolicPair) (Qq := wholePair S.pairCoordinates)
    (Q.normalizedParabolic Z) Q.ambient_preservesBracket S.preservesBracket
    hJ (product_bracket S Q) hI hB (whole_adjoint S.pairCoordinates)
    (whole_inclusion S.pairCoordinates) top_surjective Y
    Q.isCompl_parabolic_oppositeRadical.symm b (fun α : Neg ↦ α.1.1 Q.grading)
    (LieSubalgebra.inclusion Q.levi_le_parabolic Q.gradingInLevi)
    (fun i ↦ IsKilling.lie_eq_smul_of_mem_rootSpace (hb i) Q.grading)
    (fun i ↦ i.property) d hd s hs

end ClassicalFPP.SectionTen
