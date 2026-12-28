import ClassicalFPP.LeviParameterFromDerivedCharacter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraCharacterEvaluation

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option maxHeartbeats 1100000

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] leviDerived_isKilling leviDerivedCartan_isCartan

universe a g u

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Z" => Subalgebra.center ℂ
local notation "C_D" => Q.leviDerivedPositiveCartan
local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi

/-- Every infinitesimal character of the Levi action has a normalized
Cartan parameter in the inherited positive system. -/
theorem exists_leviInfinitesimalParameter (X : Representations.{u} Q.leviPair)
    (ψ : Z (U Q.l) →ₐ[ℂ] ℂ) (hψ : HasInfinitesimalCharacter X.action ψ) :
    ∃ lam : Module.Dual ℂ Q.C.h, Q.HasLeviInfinitesimalCharacter X lam := by
  let χ := ψ.comp Q.includeLeviDerivedCenter
  obtain ⟨ν₀, hν₀⟩ := exists_cartan_evaluation_of_infinitesimalCharacter
    (C_D).h (C_D).positiveElement (C_D).regular (C_D).oppositeProjection
    (existsUnique_opposite_harishChandra_projection_positive
      (C_D).h (C_D).positiveElement (C_D).regular).exists.choose_spec χ
  let ν : Module.Dual ℂ (C_D).h := ν₀.toLinearMap - (C_D).rho
  have hν : (C_D).centralCharacter ν = χ := by
    have he : cartanEnvelopingEvaluation (ν + (C_D).rho) =
        UniversalEnvelopingAlgebra.lift ℂ ν₀ := by
      apply UniversalEnvelopingAlgebra.hom_ext
      apply LieHom.ext
      intro x
      change cartanEnvelopingEvaluation (ν + (C_D).rho) (UniversalEnvelopingAlgebra.ι ℂ x) =
        (UniversalEnvelopingAlgebra.lift ℂ ν₀) (UniversalEnvelopingAlgebra.ι ℂ x)
      rw [cartanEnvelopingEvaluation_ι, UniversalEnvelopingAlgebra.lift_ι_apply]
      simp only [ν, sub_add_cancel, LieHom.coe_toLinearMap]
    change (cartanEnvelopingEvaluation (ν + (C_D).rho)).comp (C_D).oppositeProjection = χ
    rw [he, hν₀]
  exact ⟨_, Q.hasLeviInfinitesimalCharacter_of_derivedCharacter X ψ hψ ν hν⟩

end ClassicalFPP.ProperThetaStableParabolic
