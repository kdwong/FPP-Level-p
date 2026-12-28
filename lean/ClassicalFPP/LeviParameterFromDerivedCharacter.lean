import ClassicalFPP.LeviOppositeCartanProjection
import ClassicalFPP.ParabolicLeviDerivedCharacter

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

/-- The normalized Levi parameter is obtained by combining the parameter
on the derived Lie algebra with the infinitesimal character on the Lie centre. -/
theorem hasLeviInfinitesimalCharacter_of_derivedCharacter (X : Representations.{u} Q.leviPair)
    (ψ : Z (U Q.l) →ₐ[ℂ] ℂ) (hψ : HasInfinitesimalCharacter X.action ψ)
    (ν : Module.Dual ℂ (C_D).h)
    (hν : (C_D).centralCharacter ν = ψ.comp Q.includeLeviDerivedCenter) :
    Q.HasLeviInfinitesimalCharacter X
      (ν.comp Q.leviDerivedCartanProjection +
        (ψ.toLinearMap.comp Q.leviCentralGenerator).comp
          (Q.leviCenterProjection.comp j).toLinearMap) := by
  let η : Module.Dual ℂ Q.leviCenter := ψ.toLinearMap.comp Q.leviCentralGenerator
  have hη (z : Q.leviCenter) (v : X.V) : X.action (z : Q.l) v = η z • v := by
    have h := hψ (Q.leviCentralGenerator z) v
    change (UniversalEnvelopingAlgebra.lift ℂ X.action)
      (UniversalEnvelopingAlgebra.ι ℂ (z : Q.l)) v = η z • v at h
    rwa [UniversalEnvelopingAlgebra.lift_ι_apply] at h
  let lam := ν.comp Q.leviDerivedCartanProjection +
    η.comp (Q.leviCenterProjection.comp j).toLinearMap
  refine ⟨Q.leviOppositeCartanProjection, Q.leviOppositeCartanProjection_congruence, ?_⟩
  change HasInfinitesimalCharacter X.action ((cartanEnvelopingEvaluation (lam + Q.rhoL)).comp
    Q.leviOppositeCartanProjection)
  intro z v
  have hvalue : (C_D).centralCharacter ν (Q.specializeLeviCenter η z) =
      cartanEnvelopingEvaluation (lam + Q.rhoL) (Q.leviOppositeCartanProjection z) :=
    Q.centralCharacter_specializeLeviCenter Q.leviOppositeCartanProjection
      Q.leviOppositeCartanProjection_congruence η ν z
  rw [AlgHom.comp_apply, ← hvalue, hν]
  have hl := hψ (Q.includeLeviDerivedCenter (Q.specializeLeviCenter η z)) v
  have hspecial := Q.lift_eq_derived_comp_specialize X.action η hη
  rw [Q.includeLeviDerivedCenter_coe, hspecial, AlgHom.comp_apply] at hl
  have he : Q.specializeLeviEnveloping η
      (TauCeti.UniversalEnvelopingAlgebra.map ℂ Q.leviDerived.incl (Q.specializeLeviCenter η z).val) =
      (Q.specializeLeviCenter η z).val := by
    rw [← Q.includeLeviDerivedCenter_coe, ← Q.specializeLeviCenter_coe]
    exact congrArg Subtype.val
      (Q.specializeLeviCenter_includeLeviDerivedCenter η (Q.specializeLeviCenter η z))
  rw [he] at hl
  rw [hspecial, AlgHom.comp_apply, ← Q.specializeLeviCenter_coe]
  exact hl

end ClassicalFPP.ProperThetaStableParabolic
