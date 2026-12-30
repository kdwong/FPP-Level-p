import AlgebraicFPP.HCForms
import AlgebraicFPP.NestedTwist
import AlgebraicFPP.NestedWeight
import AlgebraicFPP.RelativeZuckerman
import ClassicalFPP.DeterminantTwistInfinitesimalCharacter

/-! Infinitesimal character in every degree of relative induction
for any nested pair. No regularity condition is imposed on the weight. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour.NestedNormalizedParabolicData

universe u

variable {A₀ B₁ B₂ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation] {Q₁ : ProperThetaStableParabolic P B₁} [Q₁.ambientPair.Presentation]
  {Q₂ : ProperThetaStableParabolic P B₂} [Q₂.ambientPair.Presentation] (N : NestedNormalizedParabolicData Q₁ Q₂)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "R" => N.relative

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "E" => nestedRelativeCartanEquiv N

theorem transportWeight_eval (lam : Module.Dual ℂ Q₁.C.h) :
    (cartanEnvelopingEvaluation (N.transportWeight lam)).comp (inc (E).toLieHom) =
      cartanEnvelopingEvaluation lam := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro x
  change cartanEnvelopingEvaluation (N.transportWeight lam)
    (inc (E).toLieHom (UniversalEnvelopingAlgebra.ι ℂ x)) =
      cartanEnvelopingEvaluation lam (UniversalEnvelopingAlgebra.ι ℂ x)
  rw [TauCeti.UniversalEnvelopingAlgebra.map_ι,cartanEnvelopingEvaluation_ι,
    cartanEnvelopingEvaluation_ι]
  exact N.transportWeight_apply lam x

variable {D : CompactWeightData P} (C : BottomLayerCartan D Q₂)

include C in
/-- Relative cohomological induction carries the infinitesimal
character $\lambda$ to $\lambda+\rho(\mathfrak u_1)-\rho(\mathfrak u_2)$
under the identification of the two Cartans. -/
theorem relativeInduction_character (Z : Representations.{u} Q₁.leviPair)
    (lam : Module.Dual ℂ Q₁.C.h) (hZ : Q₁.HasLeviInfinitesimalCharacter Z lam) (k : ℕ) :
    Q₂.HasLeviInfinitesimalCharacter
      (((R).rightInductionFunctor Q₂.levi_preservesBracket k).obj Z)
      (N.transportWeight (lam + Q₁.rhoU) - Q₂.rhoU) := by
  let η := (R).determinant.differential.comp N.relativeLeviInParabolic
  obtain ⟨p,hp,hχ⟩ := Q₁.exists_characterTwist_cartanCharacter Z lam hZ η 1
  change HasInfinitesimalCharacter (characterTwistAt Z.V Z.action η 1)
    ((cartanEnvelopingEvaluation (lam + (1 : ℂ) • N.determinantWeight + Q₁.rhoL)).comp p) at hχ
  rw [one_smul] at hχ
  let pr := nestedRelativeCentralProjection N
  refine ⟨(inc (E).toLieHom).comp (p.comp pr), nestedRelativeCartanProjection_congruence N p hp, ?_⟩
  change HasInfinitesimalCharacter _
    ((cartanEnvelopingEvaluation (N.transportWeight (lam + Q₁.rhoU) - Q₂.rhoU + Q₂.rhoL)).comp
      ((inc (E).toLieHom).comp (p.comp pr)))
  rw [← N.normalizedWeight, ← AlgHom.comp_assoc,N.transportWeight_eval,← AlgHom.comp_assoc]
  exact C.relative_zuckerman N Z k _ (N.normalizedCoinduction_of_twist Z _ hχ)

end ClassicalFPP.SectionFour.NestedNormalizedParabolicData
