import AlgebraicFPP.RealLanglandsQuotient
import AlgebraicFPP.OrdinaryTangentSum
import AlgebraicFPP.RealStandardDuality
import AlgebraicFPP.CartanTwistGroups

/-! Hermiticity of the prescribed ordinary Langlands quotient. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry

open SectionFour
attribute [local instance] LieRing.ofAssociativeRing
open Langlands.HarishChandra ClassicalFPP.ABPTV
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5000

variable {A₀ B O T g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing O] [HopfAlgebra ℂ O]
  [CommRing T] [HopfAlgebra ℂ T] {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {alpha : Module.Dual ℂ D.h}
  {G : CartanGeometry Q D C alpha}

namespace RealQuotient

/-- The conjugation for the compact real form associated to the given
Cartan involution. Equivariance follows from connectedness. -/
def conjugation (C : BottomLayerCartan D Q) : PairConjugation P.pairCoordinates :=
  compactConjugation C.realAdjoint
    (SectionSeven.cartanEquivariant_of_connected (P := P) C.ambientConnected)

end RealQuotient

variable (K : CompactRealization A₀)

include K in
/-- A simple quotient which also occurs as a submodule of the dual
standard module is Hermitian precisely when the Cartan involution fixes
its isomorphism class. Multiplicity one is tested on the inducing Levi. -/
theorem hermitian_iff_of_ordinary_embedding
    (J : InductionGeometry G O T)
    (Z : Representations.{0} J.leviPair) (ν : Module.Dual ℂ G.splitSpace)
    (X : HC.{0} ρX.pair) (δ : CompactType A₀)
    (ho : δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction)
    (hm : CartanPair.InducingMultiplicityOne J.leviPair
      J.data.outer.parabolicData.compact.coordinate Z δ.action)
    (hq : ComparisonData.IsPrescribedQuotient (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)
      (J.data.ordinaryFrom Z ν))
    (hi : ∃ i : ABPTV.inCoordinates (P := P.pairCoordinates) ρX X ⟶
        Representations.restrictedHermitianDual (J.data.ordinaryFrom Z ν)
          (RealQuotient.conjugation C) ρX.separates P.preservesBracket, i ≠ 0) :
    IsIsomorphicToCartanTwist (P := P) ρX X ↔ IsHermitian (P := P) ρX X := by
  obtain ⟨hx, q, hq⟩ := hq
  obtain ⟨i, hi⟩ := hi
  have hs := (ABPTV.inCoordinates_simple (P := P.pairCoordinates) ρX X).mpr hx
  have hθ := SectionSeven.cartanEquivariant_of_connected (P := P) C.ambientConnected
  exact cartanTwist_iff_hermitian_of_pairing X C.realAdjoint K.real_separating hs
    (compactRealFormPairing_of_standard_quotient X C.realAdjoint hθ K
      (J.data.ordinaryFrom Z ν) hs q hq i hi δ ho (J.outerMultiplicityOne Z δ.action hm ν))

variable (I : InductionGeometry G O T)

include K in
/-- In the real SR-V realization only discrete inducing multiplicity one
and the embedding into the dual standard module at real dominant
parameters remain to be supplied. The chosen chamber may contain walls. -/
theorem hermitian_iff_of_real_srv
    (hSRV : I.RealLanglandsRealizationStatement)
    (h23 : ABPTV.Theorem23Statement P)
    (X : HC.{0} ρX.pair) (L : ABPTV.BottomLayerInput C X) (halpha : L.lambdaA = alpha)
    (ψ : Module.Dual ℂ Q.C.h)
    (hψ : HasInfinitesimalCharacter X.obj.lieAction (Q.C.centralCharacter ψ))
    (hreal : ψ ∈ Q.C.rootSystem.rootSpan ℝ)
    (hm : ∀ (J : InductionGeometry G O T), I.SameCompactRestrictions J →
      ∀ (A : HalfRootData J), A.Proposition42ForwardStatement → A.Theorem43QuotientStatement →
      ∀ γ : Representations.{0} J.cartanPair,
        IsFineAt γ (G.lambda - G.rhoU) → J.FineOccurs γ (L.selectedLevi h23).lowestType →
        CartanPair.InducingMultiplicityOne J.leviPair
          J.data.outer.parabolicData.compact.coordinate (J.data.discreteCoefficient A.tau γ)
          L.lowestType.action)
    (hi : ∀ (J : InductionGeometry G O T), I.SameCompactRestrictions J →
      ∀ (A : HalfRootData J), A.Proposition42ForwardStatement → A.Theorem43QuotientStatement →
      ∀ γ : Representations.{0} J.cartanPair,
        IsFineAt γ (G.lambda - G.rhoU) → J.FineOccurs γ (L.selectedLevi h23).lowestType →
        (J.data.discreteCoefficient A.tau γ).IsHarishChandra →
        (J.data.discreteCoefficient A.tau γ).IsIrreducible →
        ∀ ν : Module.Dual ℂ G.splitSpace, J.IsDominant ν →
          (∀ (H : G.splitSpace) (H₀ : g₀), H.val.val = (1 : ℂ) ⊗ₜ[ℝ] H₀ → (ν H).im = 0) →
          (∃ f : J.data.innerPrincipal γ ν ⟶ (L.selectedLevi h23).inducing,
            Function.Surjective (Representations.linearMap f)) →
          let S := J.data.ordinaryFrom (J.data.discreteCoefficient A.tau γ) ν
          ComparisonData.IsPrescribedQuotient (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) S →
          ∃ i : ABPTV.inCoordinates (P := P.pairCoordinates) ρX X ⟶
            Representations.restrictedHermitianDual S (RealQuotient.conjugation C)
              ρX.separates P.preservesBracket, i ≠ 0) :
    IsIsomorphicToCartanTwist (P := P) ρX X ↔ IsHermitian (P := P) ρX X := by
  obtain ⟨J, hJ, A, h42, h43, γ, hγ, ho, hHC, hI, ν, hν, hr, hf, hq⟩ :=
    I.exists_real_prescribed_quotient_of_srv hSRV h23 X L halpha ψ hψ hreal
  exact hermitian_iff_of_ordinary_embedding K J _ ν X L.lowestType L.lowest.1
    (hm J hJ A h42 h43 γ hγ ho) hq (hi J hJ A h42 h43 γ hγ ho hHC hI ν hν hr hf hq)

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
