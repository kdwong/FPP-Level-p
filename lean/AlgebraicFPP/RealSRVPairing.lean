import AlgebraicFPP.RealLanglandsQuotient
import AlgebraicFPP.RegularLinePairing

/-! The compact real form on Langlands quotients in the real SR-V family. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry

attribute [local instance] LieRing.ofAssociativeRing

open SectionFour Langlands.HarishChandra ClassicalFPP.ABPTV ClassicalFPP.RationalComodule ClassicalFPP.SectionSeven
set_option maxRecDepth 5000
variable {A₀ B O T g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing O] [HopfAlgebra ℂ O]
  [CommRing T] [HopfAlgebra ℂ T] {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {alpha : Module.Dual ℂ D.h}
  {G : CartanGeometry Q D C alpha} (I : InductionGeometry G O T)

variable (K : CompactRealization A₀)

include K in
/-- The real Langlands realization gives the prescribed quotient. For
its discrete coefficient one needs unitarity on the real Levi algebra,
multiplicity one before induction, and regular comparison on a line.
The real parameter need only be dominant in the closed chamber. -/
theorem compactRealFormPairing_of_real_srv
    (hSRV : I.RealLanglandsRealizationStatement)
    (h23 : ABPTV.Theorem23Statement P)
    (X : HC.{0} ρX.pair) (L : ABPTV.BottomLayerInput C X) (halpha : L.lambdaA = alpha)
    (ψ : Module.Dual ℂ Q.C.h)
    (hψ : HasInfinitesimalCharacter X.obj.lieAction (Q.C.centralCharacter ψ))
    (hreal : ψ ∈ Q.C.rootSystem.rootSpan ℝ)
    (hc : ∀ (J : InductionGeometry G O T), I.SameCompactRestrictions J →
      ∀ (A : HalfRootData J), A.Proposition42ForwardStatement →
      ∀ γ : Representations.{0} J.cartanPair,
        IsFineAt γ (G.lambda - G.rhoU) → J.FineOccurs γ (L.selectedLevi h23).lowestType →
        let Z := J.data.discreteCoefficient A.tau γ
        Z.IsHarishChandra → Z.IsIrreducible →
        (∀ (H : G.splitSpace) (v : Z.V),
          Z.action (LieSubalgebra.inclusion G.cartan_le_ordinaryLevi H.val) v = 0) →
        ∀ ν : Module.Dual ℂ G.splitSpace, J.IsDominant ν →
          (∀ (H : G.splitSpace) (Y : g₀), H.val.val = (1 : ℂ) ⊗ₜ[ℝ] Y → (ν H).im = 0) →
          (∃ f : J.data.innerPrincipal γ ν ⟶ (L.selectedLevi h23).inducing,
            Function.Surjective (Representations.linearMap f)) →
          CartanPair.InducingMultiplicityOne J.leviPair
            J.data.outer.parabolicData.compact.coordinate Z L.lowestType.action ∧
          J.HasPositiveInducingForm Z ∧ J.HasRegularOppositeLine Z ν) :
    HasCompactRealFormPairing (P := P) X := by
  obtain ⟨J, hJ, A, h42, _, γ, hγ, ho, hHC, hI, ν, hν, hr, hf, hx, q, hq⟩ :=
    I.exists_real_prescribed_quotient_of_srv hSRV h23 X L halpha ψ hψ hreal
  have hprojection : C.IsLambdaA L.weight alpha := by
    simpa only [halpha] using L.projection
  have hz := A.discrete_coefficient_split_zero h42 L.lowestType L.weight L.highest
    hprojection γ hγ
  obtain ⟨hm, hp, hline⟩ := hc J hJ A h42 γ hγ ho hHC hI hz ν hν hr hf
  have hs := (inCoordinates_simple (P := P.pairCoordinates) ρX X).mpr hx
  exact J.compactRealFormPairing_of_regular_line _ ν K X hs hHC
    ⟨_, 𝟙 _, q, fun _ _ h ↦ h, hq⟩ L.lowestType L.lowest.1 hm hr hp hline

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
