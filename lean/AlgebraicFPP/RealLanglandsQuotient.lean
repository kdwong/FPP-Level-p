import ClassicalFPP.ExternalRealFineLanglandsQuotient

/-! Ordinary realization with the prescribed quotient and a real continuous parameter. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry

open SectionFour
attribute [local instance] LieRing.ofAssociativeRing
universe u

variable {A₀ B O T g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing O] [HopfAlgebra ℂ O]
  [CommRing T] [HopfAlgebra ℂ T] {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {alpha : Module.Dual ℂ D.h}
  {G : CartanGeometry Q D C alpha}

variable (I : InductionGeometry G O T)

/-- For a real infinitesimal character, retain the actual choice of the
ordinary parabolic, the discrete coefficient, its irreducibility, the
reality and dominance of the continuous parameter and the quotient map.
The classification hypothesis is the real SR-V realization statement. -/
theorem exists_real_prescribed_quotient_of_srv
    (hSRV : I.RealLanglandsRealizationStatement)
    (h23 : ABPTV.Theorem23Statement P)
    (X : Langlands.HarishChandra.HC.{u} ρX.pair)
    (L : ABPTV.BottomLayerInput C X) (halpha : L.lambdaA = alpha)
    (ψ : Module.Dual ℂ Q.C.h)
    (hψ : HasInfinitesimalCharacter X.obj.lieAction (Q.C.centralCharacter ψ))
    (hreal : ψ ∈ Q.C.rootSystem.rootSpan ℝ) :
    ∃ J : InductionGeometry G O T,
      I.SameCompactRestrictions J ∧
      ∃ K : HalfRootData J,
        K.Proposition42ForwardStatement ∧ K.Theorem43QuotientStatement ∧
        ∃ gamma : Representations.{u} J.cartanPair,
        IsFineAt gamma (G.lambda - G.rhoU) ∧
        J.FineOccurs gamma (L.selectedLevi h23).lowestType ∧
        (J.data.discreteCoefficient K.tau gamma).IsHarishChandra ∧
        (J.data.discreteCoefficient K.tau gamma).IsIrreducible ∧
        ∃ nu : Module.Dual ℂ G.splitSpace, J.IsDominant nu ∧
          (∀ (H : G.splitSpace) (H₀ : g₀), H.val.val = (1 : ℂ) ⊗ₜ[ℝ] H₀ → (nu H).im = 0) ∧
          (∃ f : J.data.innerPrincipal gamma nu ⟶ (L.selectedLevi h23).inducing,
            Function.Surjective (Representations.linearMap f)) ∧
          ComparisonData.IsPrescribedQuotient (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)
            (J.data.ordinaryFrom (J.data.discreteCoefficient K.tau gamma) nu) := by
  obtain ⟨J, hcompact, K, h42, h43, gamma, hgamma, hocc, nu, hnu, hr, f, hf⟩ :=
    hSRV h23 X L halpha ψ hψ hreal
  have hprojection : C.IsLambdaA L.weight alpha := by
    simpa only [halpha] using L.projection
  obtain ⟨hHC, hI⟩ := K.discrete_coefficient_properties h42
    L.lowestType L.weight L.highest hprojection gamma hgamma
  exact ⟨J, hcompact, K, h42, h43, gamma, hgamma, hocc, hHC, hI, nu, hnu, hr, ⟨f, hf⟩,
    h43 h23 X L halpha gamma hgamma nu hnu ⟨f, hf⟩⟩

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
