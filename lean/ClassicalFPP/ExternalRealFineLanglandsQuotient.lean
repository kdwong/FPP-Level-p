import ClassicalFPP.ExternalFineLanglandsQuotient

/-! The authorized SR--V/Langlands realization for real infinitesimal
character. This reusable external hypothesis retains the prescribed
representation, its occurring fine character, the same continuous
parameter and both supplied correspondence statements.

Reference: Salamanca--Riba--Vogan, Proposition 4.1(c), Proposition 4.2,
and Theorem 4.3, pp. 1088--1090, https://emis.de/ft/50746.
Proposition 4.1(c) identifies the infinitesimal parameter with
(lambda_a,nu), and Theorem 4.3 preserves nu. For real infinitesimal
character its split component is real. This classification input is
an explicit hypothesis; no global axiom is introduced.
-/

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

/-- The real-infinitesimal-character instance of the supplied Langlands
classification. Reality is intrinsic: the infinitesimal parameter belongs
to the real span of the full complex roots. The conclusion retains its
actual real continuous inducing parameter on the actual real split space.
The ordinary parabolic is chosen with this parameter, including parameters
on walls of its closed positive chamber. -/
def RealLanglandsRealizationStatement (I : InductionGeometry G O T) : Prop :=
  ∀ (h23 : ABPTV.Theorem23Statement P)
    (X : Langlands.HarishChandra.HC.{u} ρX.pair)
    (L : ABPTV.BottomLayerInput C X), L.lambdaA = alpha →
    ∀ psi : Module.Dual ℂ Q.C.h,
      Langlands.RealCoveringGroups.HasInfinitesimalCharacter X.obj.lieAction (Q.C.centralCharacter psi) →
      psi ∈ Q.C.rootSystem.rootSpan ℝ →
      ∃ J : InductionGeometry G O T,
        I.SameCompactRestrictions J ∧
        ∃ K : HalfRootData J,
          K.Proposition42ForwardStatement ∧ K.Theorem43QuotientStatement ∧
          ∃ gamma : Representations.{u} J.cartanPair,
            IsFineAt gamma (G.lambda - G.rhoU) ∧
            J.FineOccurs gamma (L.selectedLevi h23).lowestType ∧
            ∃ nu : Module.Dual ℂ G.splitSpace, J.IsDominant nu ∧
              (∀ (H : G.splitSpace) (H₀ : g₀),
                H.val.val = (1 : ℂ) ⊗ₜ[ℝ] H₀ → (nu H).im = 0) ∧
              ∃ f : J.data.innerPrincipal gamma nu ⟶ (L.selectedLevi h23).inducing,
                Function.Surjective (Representations.linearMap f)

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
