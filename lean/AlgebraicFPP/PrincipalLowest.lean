import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalInducedSigns
import AlgebraicFPP.PrincipalInitialFlag

/-! Lowest types in ordinary induction from a minimal spin coefficient. -/
noncomputable section
open Module Representation ClassicalFPP.RationalComodule Langlands.RealCoveringGroups WithConv
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open SectionSix
open LieAlgebra
open Representation Langlands.HarishChandra CategoryTheory OrdinaryInduction RationalComodule
open SectionFour SignedOrder Representations

variable {r : ℕ} {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [ρ : P.pairCoordinates.Presentation]
  {B m : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing m] [LieAlgebra ℂ m]
  {M : GKCoordinates B m} [M.Presentation] (Z : Representations.{0} M)
  {U : Type} [AddCommGroup U] [Module ℂ U] (ν ξ : Dual ℂ U) {μ τ : CompactType A}
  (K : ABPTV.CompactRealization A)

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700
variable (F : PlaneFlags P M U r) {l : Fin r → ℕ} {I : Finset (Fin r)} {j : Fin r}



variable {D : CompactWeightData P}
    {B₀ : Type} [CommRing B₀] [HopfAlgebra ℂ B₀] {Q : ProperThetaStableParabolic P B₀}
    (C : BottomLayerCartan D Q)
    {s b : ℕ} (E : Basis (Fin s ⊕ Fin b) ℂ D.h)
    (T : SpinTorus D E)


open OrdinaryGrading
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] (H : ℂ ⊗[ℝ] g) [pc : (splitLevi P H).Presentation]
    [MeasurableSpace K.K] [BorelSpace K.K]

include C K in
theorem PlaneFlags.lowest_of_spin
    (G₁ : PlaneFlags P (splitLevi P H) U r) (q : Grade r)
    (hF : IsFlag P (rationalStabilizerRestriction P.adjoint H) H (G₁.flag q))
    (W : Representations.{0} (splitLevi P H)) (hW : finrank ℂ W.V = 1)
    (X : Representations.{0} P.pairCoordinates)
    (hs : IsSubquotient X (G₁.member W ν ξ origin q))
    (ho : μ.Occurs X.coaction)
    (hz : ∀ Y, atPoint T.z P.adjoint Y = Y)
    {χ : Dual ℂ D.h} (hw : D.IsHighestWeight μ χ)
    (hi : ∀ i, |(E.dualBasis.repr χ i).re| = 1/2)
    (ne : Nonempty (Fin s ⊕ Fin b))
    (hb : ∀ {τ : CompactType A} {ψ : Dual ℂ D.h}, D.IsHighestWeight τ ψ →
      (∀ w, atPoint T.z μ.action w = -w) → (∀ w, atPoint T.z τ.action w = -w) →
      D.cost χ ≤ D.cost ψ) :
    D.IsLowest (G₁.member W ν ξ origin q).coaction μ := by
  have hμ := G₁.occurs W ν ξ K q q origin origin X hs ho
  have hu := central_half_type C E T hz hw hi (Classical.choice ne)
  obtain ⟨c,hc,hk,ha⟩ := central_point_at_stabilizer (P := P) C.ambientConnected H T.z hz
  refine ⟨hμ,χ,hw,fun τ ψ hτ hψ ↦ hb hψ hu ?_⟩
  exact G₁.spin_sign W ν ξ C E T q origin hμ hW c hk ha hz
    (by rw [hF.compact,hc]) hu hτ

#print axioms PlaneFlags.lowest_of_spin
end ClassicalFPP.SectionSeven
