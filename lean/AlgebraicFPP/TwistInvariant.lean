import ClassicalFPP.EnvelopingCharacterTranslation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InfinitesimalCharacterLieEquiv

/-! Translation by a fixed Lie character preserves the invariance
of the infinitesimal character. -/

noncomputable section
open UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing

variable {L W : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup W] [Module ℂ W]
local notation "Z" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)

theorem invariant_character_twist [Nontrivial W] (d : L →ₗ⁅ℂ⁆ Module.End ℂ W)
    (f : L ≃ₗ⁅ℂ⁆ L) (η : L →ₗ⁅ℂ⁆ ℂ) (hη : ∀ X, η (f X) = η X)
    {χ : Z →ₐ[ℂ] ℂ} (hχ : HasInfinitesimalCharacter d χ)
    (he : χ.comp (envelopingCenterMapOfLieEquiv f) = χ)
    (t : ℂ) {ξ : Z →ₐ[ℂ] ℂ} (hξ : HasInfinitesimalCharacter (characterTwistAt W d η t) ξ) :
    ξ.comp (envelopingCenterMapOfLieEquiv f) = ξ := by
  let T := characterTranslationCenter η t
  let F := envelopingCenterMapOfLieEquiv f
  have hn (z : Z) : T (F z) = F (T z) := by
    have h := characterTranslation_natural η t f.toLieHom
    rw [show η.comp f.toLieHom = η from LieHom.ext hη] at h
    apply Subtype.ext
    exact DFunLike.congr_fun h z.val
  have ht (z : Z) : ξ z = χ (T z) := by
    obtain ⟨v,hv⟩ := exists_ne (0 : W)
    have h := hξ z v
    rw [lift_characterTwistAt] at h
    change lift ℂ d (T z).val v = ξ z • v at h
    exact smul_left_injective ℂ hv (h.symm.trans (hχ (T z) v))
  apply AlgHom.ext
  intro z
  change ξ (F z) = ξ z
  rw [ht,ht,hn]
  exact DFunLike.congr_fun he (T z)

end ClassicalFPP
