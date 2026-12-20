import LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraModules
import Mathlib.RingTheory.Finiteness.Basic

/-! Finite generation of a Lie action is preserved by a Lie algebra isomorphism. -/

noncomputable section
open Langlands.RealCoveringGroups

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g h V : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  [AddCommGroup V] [Module ℂ V]

/-- A change of Lie algebra by an isomorphism preserves finite generation
over the ordinary universal enveloping algebra. -/
theorem isFinitelyGeneratedLieAction_comp_lieEquiv
    (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V) (e : h ≃ₗ⁅ℂ⁆ g)
    (hσ : IsFinitelyGeneratedLieAction σ) :
    IsFinitelyGeneratedLieAction (σ.comp e.toLieHom) := by
  let A := UniversalEnvelopingAlgebra ℂ g
  let B := UniversalEnvelopingAlgebra ℂ h
  let φ : A →ₐ[ℂ] B := UniversalEnvelopingAlgebra.lift ℂ
    ((UniversalEnvelopingAlgebra.ι ℂ).comp e.symm.toLieHom)
  have he : (UniversalEnvelopingAlgebra.lift ℂ (σ.comp e.toLieHom)).comp φ =
      UniversalEnvelopingAlgebra.lift ℂ σ := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    change UniversalEnvelopingAlgebra.lift ℂ (σ.comp e.toLieHom)
      (φ (UniversalEnvelopingAlgebra.ι ℂ X)) =
        UniversalEnvelopingAlgebra.lift ℂ σ (UniversalEnvelopingAlgebra.ι ℂ X)
    have hφ : φ (UniversalEnvelopingAlgebra.ι ℂ X) =
        UniversalEnvelopingAlgebra.ι ℂ (e.symm X) :=
      UniversalEnvelopingAlgebra.lift_ι_apply ℂ _ X
    rw [hφ, UniversalEnvelopingAlgebra.lift_ι_apply,
      UniversalEnvelopingAlgebra.lift_ι_apply]
    exact congrArg σ (e.apply_symm_apply X)
  let MA := Module.compHom V (UniversalEnvelopingAlgebra.lift ℂ σ).toRingHom
  let MB := Module.compHom V
    (UniversalEnvelopingAlgebra.lift ℂ (σ.comp e.toLieHom)).toRingHom
  let := MA
  let : Module.Finite A V := hσ
  let f : @LinearMap A B _ _ φ.toRingHom V V _ _ MA MB :=
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun a v ↦ by
        change (UniversalEnvelopingAlgebra.lift ℂ σ a) v =
          (UniversalEnvelopingAlgebra.lift ℂ (σ.comp e.toLieHom) (φ a)) v
        exact congrArg (fun T : Module.End ℂ V ↦ T v) (DFunLike.congr_fun he a).symm }
  exact Module.Finite.of_surjective f Function.surjective_id

end ClassicalFPP
