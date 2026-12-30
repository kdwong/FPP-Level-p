import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.ExteriorZuckerman
import ClassicalFPP.PairHeckeRestriction

/-! An exterior factor in an identification of a normalized cohomological induction. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv TauCeti.Comodule
open scoped Classical TensorProduct RingTheory.LinearMap
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour
open RationalComodule Representations SectionTen

theorem exterior_cohomology_iso {A B I g₀ h : Type}
    [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
    [CommRing I] [HopfAlgebra ℝ I] [LieRing g₀] [LieAlgebra ℝ g₀]
    [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
    [LieRing h] [LieAlgebra ℂ h]
    {P : CartanPair A g₀} [P.pairCoordinates.Presentation]
    (Q : ProperThetaStableParabolic P (ℂ ⊗[ℝ] I)) [Q.ambientPair.Presentation]
    (S : GKCoordinates (ℂ ⊗[ℝ] B) h) [S.Presentation]
    (hK : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] B)))
    (hJ : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (I ⊗[ℝ] B)))
    (Y : Representations.{0} S) (hY : HasFiniteMultiplicities Y.coaction)
    (M : Representations.{0} Q.leviPair) (q : ℕ)
    {U : Representations.{0} (productPairCoordinates Q.ambientPair S)}
    {V : Representations.{0} (productPairCoordinates P.pairCoordinates S)}
    (e : Nonempty (productPairTensor Q.ambientPair S hJ (Q.normalizedCoinduced M) Y ≅ U))
    (a : (zuckermanDerived
        (inferInstance : (productPairCoordinates P.pairCoordinates S).Presentation).preservesBracket
        (inferInstance : (productPairCoordinates Q.ambientPair S).Presentation).preservesBracket
        (productPairCoordinates_restrictFirst P.pairCoordinates S
          Q.compactPairRestriction).coordinate.toCoalgHom.toLinearMap q).obj U ≅ V) :
    Nonempty (productPairTensor P.pairCoordinates S hK (Q.rightCohomologicalInduction q M) Y ≅ V) :=
  let Γ := zuckermanDerived
    (inferInstance : (productPairCoordinates P.pairCoordinates S).Presentation).preservesBracket
    (inferInstance : (productPairCoordinates Q.ambientPair S).Presentation).preservesBracket
    (productPairCoordinates_restrictFirst P.pairCoordinates S
      Q.compactPairRestriction).coordinate.toCoalgHom.toLinearMap q
  ⟨exteriorZuckerman S Q.compactPairRestriction hK hJ Y hY (Q.normalizedCoinduced M) q ≪≫
    Γ.mapIso (Classical.choice e) ≪≫ a⟩

end ClassicalFPP.SectionFour
