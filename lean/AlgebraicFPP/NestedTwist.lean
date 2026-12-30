import ClassicalFPP.NestedParabolicDeterminants
import ClassicalFPP.SectionFourNestedRelativeCharacters
import ClassicalFPP.RationalCoinducedInfinitesimalCharacter

/-! Passage from the relative subalgebra to the normalized
coinduction functor, without identifying the parabolics by definition. -/

noncomputable section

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
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q₁ : ProperThetaStableParabolic P B₁} [Q₁.ambientPair.Presentation]
  {Q₂ : ProperThetaStableParabolic P B₂} [Q₂.ambientPair.Presentation] (N : NestedNormalizedParabolicData Q₁ Q₂)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "R" => N.relative

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "U" => UniversalEnvelopingAlgebra ℂ

private theorem twistedCoinduction
    (J : LieSubalgebra ℂ Q₂.l) (hJ : J = Q₁.q.comap Q₂.l.incl)
    (π : J →ₗ⁅ℂ⁆ Q₁.l)
    (hπ : ∀ x : J,
      let h : ((x : Q₂.l) : 𝔤) ∈ Q₁.q :=
        (congrArg (fun S : LieSubalgebra ℂ Q₂.l ↦ (x : Q₂.l) ∈ S) hJ).mp x.property
      π x = Q₁.projection ⟨((x : Q₂.l) : 𝔤), h⟩)
    (j : Q₁.l →ₗ⁅ℂ⁆ J) (hj : ∀ x : Q₁.l, ((j x : Q₂.l) : 𝔤) = (x : 𝔤))
    (ψ : J →ₗ⁅ℂ⁆ ℂ)
    {V : Type u} [AddCommGroup V] [Module ℂ V] (σ : Q₁.l →ₗ⁅ℂ⁆ Module.End ℂ V)
    (χ : Subalgebra.center ℂ (U Q₁.l) →ₐ[ℂ] ℂ)
    (hχ : HasInfinitesimalCharacter (characterTwistAt V σ (ψ.comp j) 1) χ) :
    HasInfinitesimalCharacter (EnvelopingCoinduction.action J
      (characterTwistAt V (σ.comp π) ψ 1)) (χ.comp (nestedRelativeCentralProjection N)) := by
  subst J
  have he : π = nestedRelativeFineProjection N := LieHom.ext hπ
  have hs : j = nestedRelativeFineSection N := by
    apply LieHom.ext
    intro x
    exact Subtype.ext (Subtype.ext (hj x))
  subst π
  subst j
  rw [nestedRelative_characterTwist_inflation N]
  exact nestedRelative_envelopingCoinduced_hasInfinitesimalCharacter N _ _ hχ

theorem normalizedCoinduction_of_twist
    (Z : Representations.{u} Q₁.leviPair)
    (χ : Subalgebra.center ℂ (U Q₁.l) →ₐ[ℂ] ℂ)
    (hχ : HasInfinitesimalCharacter (characterTwistAt Z.V Z.action
      ((R).determinant.differential.comp N.relativeLeviInParabolic) 1) χ) :
    HasInfinitesimalCharacter (((R).normalizedCoinductionFunctor).obj Z).action
      (χ.comp (nestedRelativeCentralProjection N)) := by
  let Zp := ((R).normalizedInflationFunctor).obj Z
  refine RationalCoinduction.hasInfinitesimalCharacter_of_enveloping
    (R).parabolic Zp (R).ambient_bracket ?_
  exact N.twistedCoinduction (R).parabolic N.parabolic_eq (R).projection N.projection_eq
    N.relativeLeviInParabolic (fun _ ↦ rfl) (R).determinant.differential Z.action χ hχ

end ClassicalFPP.SectionFour.NestedNormalizedParabolicData
