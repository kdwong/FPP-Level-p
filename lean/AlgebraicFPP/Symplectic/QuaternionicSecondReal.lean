import AlgebraicFPP.Symplectic.QuaternionicPair
import ClassicalFPP.SectionFiveQuaternionicCompactWeightData
import AlgebraicFPP.Symplectic.SecondRealPoints
import AlgebraicFPP.Symplectic.ClosedRealSubgroup
import AlgebraicFPP.Symplectic.ProductRealPoints
import ClassicalFPP.SectionFiveQuaternionicCompactness

/-! The real form of the second compact factor of a quaternionic Levi. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.SectionThree
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

local notation "K[" r "," t "]" => quaternionicCompactProductCoordinateAlgebra r t
local notation "P[" r "," t "]" => originalQuaternionicSymplecticCartanPair r t
open CategoryTheory
open RationalComodule CompactMultiplicity
attribute [local instance 100] LieRing.ofAssociativeRing


open CategoryTheory AlgebraicGeometry Scheme Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj

local notation "R[" t "]" => quaternionicCompactCoordinateAlgebra t
local notation "Kreal[" t "]" => points ℝ (Spec (CommRingCat.of R[t])) ℝ
variable {p q r t : ℕ}
local notation "κ" => productPointHom R[p] R[q]
  (CompactRealPoints.pointHom R[p]) (CompactRealPoints.pointHom R[q])


private local instance (t : ℕ) : TopologicalSpace Kreal[t] :=
  realPointsTopology (Spec (CommRingCat.of R[t]))
private local instance (t : ℕ) : IsTopologicalGroup Kreal[t] :=
  realPoints_isTopologicalGroup (G := Spec (CommRingCat.of R[t]))
private local instance (t : ℕ) : T2Space Kreal[t] :=
  realPoints_t2Space (Spec (CommRingCat.of R[t]))
private local instance (t : ℕ) : CompactSpace Kreal[t] :=
  compactSpace_quaternionicCompactRealPoints t
variable {A B l : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing l] [LieAlgebra ℂ l] {P₂ : GKCoordinates (ℂ ⊗[ℝ] A) l} [P₂.Presentation]
  {Γ : PairConjugation P₂}
  {Q : ProperThetaStableParabolic (originalQuaternionicSymplecticCartanPair p q) B}
  [Q.ambientPair.Presentation]
  (C : BottomLayerCartan (originalQuaternionicCompactWeightData p q) Q)

include C in
theorem quaternionic_second_real
    (E : LeviProductCoordinates (Q.leviPairConjugation C.realAdjoint)
      (quaternionicRealStructure r t) Γ) :
    CompactRealization Γ := by
  obtain ⟨hs,hf⟩ := quaternionicCompactPair_real_points p q
  obtain ⟨T,hT,u,hu,hsep,hfix,_⟩ := closed_real_subgroup
    (CoordinateConjugation.complexification (K[p,q]))
    (Q.compactLeviCoordinateConjugation C.realAdjoint) (κ)
    (continuous_productPointHom R[p] R[q] _ _
      (CompactRealPoints.continuous_evaluation R[p])
      (CompactRealPoints.continuous_evaluation R[q])) hs hf
    (product_real_points_full R[p] R[q]) Q.restriction
    (Q.compactLeviCoordinateConjugation_apply C.realAdjoint)
    Q.restriction_surjective C.leviPoints
  letI : CompactSpace T := isCompact_iff_compactSpace.mp hT.isCompact
  exact E.compact_second u hu hsep hfix

end ClassicalFPP.SectionFive
