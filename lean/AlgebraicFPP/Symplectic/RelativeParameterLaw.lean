import AlgebraicFPP.Symplectic.RelativeCartanParameter

/-! A common statement of the relative infinitesimal character for
all inducing modules and cohomology degrees. -/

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


/-- Character formula at a specified function of the inducing parameter. -/
abbrev RelativeParameterLaw (ν : Module.Dual ℂ Q₁.C.h → Module.Dual ℂ Q₂.C.h) : Prop :=
  ∀ (Z : Representations.{u} Q₁.leviPair) (lam : Module.Dual ℂ Q₁.C.h),
    Q₁.HasLeviInfinitesimalCharacter Z lam → ∀ k : ℕ,
    Q₂.HasLeviInfinitesimalCharacter
      ((N.relative.rightInductionFunctor Q₂.levi_preservesBracket k).obj Z) (ν lam)

theorem relativeParameterLaw {D : CompactWeightData P} (C : BottomLayerCartan D Q₂)
    (w ν : Module.Dual ℂ Q₁.C.h → Module.Dual ℂ Q₂.C.h)
    (hw : ∀ lam, N.transportWeight (lam + N.determinantWeight + Q₁.rhoL) = w lam)
    (hν : ∀ lam, w lam - Q₂.rhoL = ν lam) :
    N.RelativeParameterLaw ν := by
  intro Z lam hZ k
  rw [← hν]
  exact N.relative_derived_parameter C Z lam hZ k _ (hw lam)

end ClassicalFPP.SectionFour.NestedNormalizedParabolicData
