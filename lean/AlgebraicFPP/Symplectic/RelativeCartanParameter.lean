import AlgebraicFPP.Symplectic.TwistCartanCharacter
import AlgebraicFPP.Symplectic.RelativeCharacterAtProjection

/-! The central character on the common Cartan of two nested parabolics. -/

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

/-- Rational relative coinduction has the Cartan character obtained
from the fine determinant twist followed by the central projection. -/
theorem relative_cartan_parameter
    (Z : Representations.{u} Q₁.leviPair) (lam : Module.Dual ℂ Q₁.C.h)
    (hZ : Q₁.HasLeviInfinitesimalCharacter Z lam)
    (w : Module.Dual ℂ Q₂.C.h)
    (hw : N.transportWeight (lam + N.determinantWeight + Q₁.rhoL) = w) :
    ∃ p : Subalgebra.center ℂ (U Q₂.l) →ₐ[ℂ] U Q₂.C.h,
      (∀ z : Subalgebra.center ℂ (U Q₂.l), z.val -
        inc (LieSubalgebra.inclusion Q₂.cartan_le_levi) (p z) ∈
          Submodule.span ℂ {v : U Q₂.l |
            ∃ (x : Q₂.leviPositiveRootSubalgebra) (u : U Q₂.l),
              v = UniversalEnvelopingAlgebra.ι ℂ (x : Q₂.l) * u}) ∧
      HasInfinitesimalCharacter (((R).normalizedCoinductionFunctor).obj Z).action
        ((cartanEnvelopingEvaluation w).comp p) := by
  subst w
  let η := (R).determinant.differential.comp N.relativeLeviInParabolic
  obtain ⟨p,hp,hχ⟩ := Q₁.exists_characterTwist_cartanCharacter Z lam hZ η 1
  change HasInfinitesimalCharacter (characterTwistAt Z.V Z.action η 1)
    ((cartanEnvelopingEvaluation (lam + (1 : ℂ) • N.determinantWeight + Q₁.rhoL)).comp p) at hχ
  rw [one_smul] at hχ
  let pr := nestedRelativeCentralProjection N
  refine ⟨(inc (E).toLieHom).comp (p.comp pr), nestedRelativeCartanProjection_congruence N p hp, ?_⟩
  rw [← AlgHom.comp_assoc,N.transportWeight_eval]
  exact N.normalized_cartan_character Z _ p hχ

variable {D : CompactWeightData P} (C : BottomLayerCartan D Q₂)

include C in
theorem relative_derived_parameter
    (Z : Representations.{u} Q₁.leviPair) (lam : Module.Dual ℂ Q₁.C.h)
    (hZ : Q₁.HasLeviInfinitesimalCharacter Z lam) (k : ℕ)
    (w : Module.Dual ℂ Q₂.C.h)
    (hw : N.transportWeight (lam + N.determinantWeight + Q₁.rhoL) = w) :
    Q₂.HasLeviInfinitesimalCharacter
      (((R).rightInductionFunctor Q₂.levi_preservesBracket k).obj Z) (w - Q₂.rhoL) := by
  obtain ⟨p,hp,hχ⟩ := N.relative_cartan_parameter Z lam hZ w hw
  exact N.derived_character_of_projection C Z k w p hp hχ

end ClassicalFPP.SectionFour.NestedNormalizedParabolicData
