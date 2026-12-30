import ClassicalFPP.MatrixCentralCongruence

noncomputable section
open Langlands.RealCoveringGroups
set_option autoImplicit false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing
open TauCeti.UniversalEnvelopingAlgebra
variable {g h V : Type*} [LieRing g] [LieAlgebra ℂ g]
    [LieRing h] [LieAlgebra ℂ h] [AddCommGroup V] [Module ℂ V]

/-- Transport of a central character into a chosen system of Lie algebra
coordinates. No assumption of semisimplicity is needed. -/
theorem character_in_coordinates (E : g ≃ₗ⁅ℂ⁆ h)
    {d : g →ₗ⁅ℂ⁆ Module.End ℂ V}
    {χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ h) →ₐ[ℂ] ℂ}
    (hχ : HasInfinitesimalCharacter d (χ.comp (envelopingCenterMapOfLieEquiv E))) :
    HasInfinitesimalCharacter (d.comp E.symm.toLieHom) χ := by
  intro z v
  have he : envelopingCenterMapOfLieEquiv E (envelopingCenterMapOfLieEquiv E.symm z) = z := by
    apply Subtype.ext
    change mapEquiv ℂ E (mapEquiv ℂ E.symm z.val) = z.val
    rw [← mapEquiv_symm]
    exact (mapEquiv ℂ E).apply_symm_apply _
  have hx := HasInfinitesimalCharacter.comp_lieEquiv E.symm hχ z v
  simp only [AlgHom.comp_apply,he] at hx
  exact hx

end ClassicalFPP.ABPTV
