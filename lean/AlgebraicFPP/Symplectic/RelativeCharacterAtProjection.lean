import AlgebraicFPP.NestedCharacter

/-! Passage of the normalized central character through the derived functor. -/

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

variable {D : CompactWeightData P} (C : BottomLayerCartan D Q₂)

include C in
/-- Any full Cartan projection which computes the central character of
the normalized coinduced module computes it in every derived degree. -/
theorem derived_character_of_projection (Z : Representations.{u} Q₁.leviPair) (k : ℕ)
    (weight₀ : Module.Dual ℂ Q₂.C.h)
    (p : Subalgebra.center ℂ (U Q₂.l) →ₐ[ℂ] U Q₂.C.h)
    (hp : ∀ z : Subalgebra.center ℂ (U Q₂.l), z.val -
        inc (LieSubalgebra.inclusion Q₂.cartan_le_levi) (p z) ∈
          Submodule.span ℂ {v : U Q₂.l |
            ∃ (x : Q₂.leviPositiveRootSubalgebra) (w : U Q₂.l),
              v = UniversalEnvelopingAlgebra.ι ℂ (x : Q₂.l) * w})
    (hχ : HasInfinitesimalCharacter (((R).normalizedCoinductionFunctor).obj Z).action
        ((cartanEnvelopingEvaluation weight₀).comp p)) :
    Q₂.HasLeviInfinitesimalCharacter
      (((R).rightInductionFunctor Q₂.levi_preservesBracket k).obj Z) (weight₀ - Q₂.rhoL) := by
  refine ⟨p,hp,?_⟩
  change HasInfinitesimalCharacter _
    ((cartanEnvelopingEvaluation (weight₀ - Q₂.rhoL + Q₂.rhoL)).comp p)
  rw [sub_add_cancel]
  exact C.relative_zuckerman N Z k _ hχ

end ClassicalFPP.SectionFour.NestedNormalizedParabolicData
