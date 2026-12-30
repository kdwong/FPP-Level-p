import ClassicalFPP.DeterminantTwistInfinitesimalCharacter
import ClassicalFPP.NilradicalInvariantCentralAction

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open scoped TensorProduct

set_option quotPrecheck false

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g u

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Z" => Subalgebra.center ℂ

/-- The determinant translation between the two relative central projections
gives the ambient shift by the half-sum of the nilradical roots. -/
theorem ambientCharacter_of_invariantCentralTranslation
    (X : Representations.{u} Q.leviPair) (hX : Nontrivial X.V)
    (lam : Module.Dual ℂ Q.C.h) (hlam : Q.HasLeviInfinitesimalCharacter X lam)
    (ψ : Z (U Q.l) →ₐ[ℂ] ℂ) (hψ : HasInfinitesimalCharacter X.action ψ)
    (χ : Q.C.Center →ₐ[ℂ] ℂ)
    (hχ : ∀ z : Q.C.Center, ψ (Q.invariantCentralProjection z) = χ z)
    (hshift : ∀ z : Q.C.Center, Q.invariantCentralProjection z =
      characterTranslationCenter Q.leviRhoUCharacter 2 (ParabolicPBW.centralProjection Q z)) :
    χ = Q.C.centralCharacter (lam + Q.rhoU) := by
  let ψ' := ψ.comp (characterTranslationCenter Q.leviRhoUCharacter 2)
  have hψ' : HasInfinitesimalCharacter
      (characterTwistAt X.V X.action Q.leviRhoUCharacter 2) ψ' := by
    intro a v
    rw [lift_characterTwistAt, AlgHom.comp_apply, ← characterTranslationCenter_coe]
    exact hψ _ v
  obtain ⟨ξ, hξ, hξg⟩ := Q.exists_leviRhoTwist_centralCharacter X lam hlam 2
  let _ := hX
  obtain ⟨v, hv⟩ := exists_ne (0 : X.V)
  have he : ξ = ψ' := by
    apply AlgHom.ext
    intro a
    exact (smul_left_injective ℂ hv) ((hξ a v).symm.trans (hψ' a v))
  have hχ' : χ = ψ'.comp (ParabolicPBW.centralProjection Q) := by
    apply AlgHom.ext
    intro z
    have hz := hχ z
    rw [hshift z] at hz
    exact hz.symm
  rw [he, show (2 : ℂ) - 1 = 1 by norm_num, one_smul] at hξg
  exact hχ'.trans hξg

end ClassicalFPP.ProperThetaStableParabolic
