import SharedGK.Modules.Basic
import AlgebraicFPP.CartanFactorRoots
import ClassicalFPP.CentralizerTraceCharacter
import ClassicalFPP.ParabolicRhoTrace
import TauCeti.Algebra.Lie.Reductive.Basic

/-! The nilradical shift on a semisimple direct factor of the Levi. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 510000

namespace ClassicalFPP.CartanFactor
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A g} {Q : ProperThetaStableParabolic P B}
  {L S : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
  [LieRing S] [LieAlgebra ℂ S]
  {C : PositiveCartan L} {e : (L × S) ≃ₗ⁅ℂ⁆ Q.l} (F : CartanFactor Q C e)

/-- The exterior shift vanishes on a semisimple factor. In particular this
applies to the retained orthogonal factor of Lemma 7.3. -/
theorem rhoU_zero (H : C.h) : Q.rhoU (F.inclusion H) = 0 := by
  rw [← Q.leviRhoUCharacter_restrict,F.include_eq]
  let χ := Q.leviRhoUCharacter.comp (e.toLieHom.comp (LieHom.inl ℂ L S))
  apply lieCharacter_zero_on_derived χ H.val
  have hperfect : derivedSeries ℂ L 1 = ⊤ := by
    letI : HasCentralRadical ℂ L := ⟨by rw [radical_eq_bot, LieAlgebra.center_eq_bot]⟩
    have h := TauCeti.sup_center_derivedSeries_eq_top ℂ L
    simpa only [LieAlgebra.center_eq_bot, bot_sup_eq] using h
  rw [hperfect]
  exact LieSubmodule.mem_top _

theorem unshifted_parameter (ξ : Module.Dual ℂ Q.C.h) :
    (ξ - Q.rhoU).comp F.inclusion.toLinearMap = ξ.comp F.inclusion.toLinearMap := by
  ext H
  exact (congrArg (ξ (F.inclusion H) - ·) (F.rhoU_zero H)).trans (sub_zero _)

#print axioms unshifted_parameter
end ClassicalFPP.CartanFactor
