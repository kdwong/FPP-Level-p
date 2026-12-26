import LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraModules
import Mathlib.RingTheory.Finiteness.Basic

/-! Finite generation of a Lie action is preserved by a split Lie algebra pullback. -/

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

/-- Finite generation passes to a split Lie algebra pullback. -/
theorem isFinitelyGeneratedLieAction_comp_split
    (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V) (e : h →ₗ⁅ℂ⁆ g) (s : g →ₗ⁅ℂ⁆ h)
    (hs : Function.RightInverse s e)
    (hσ : IsFinitelyGeneratedLieAction σ) :
    IsFinitelyGeneratedLieAction (σ.comp e) := by
  let A := UniversalEnvelopingAlgebra ℂ g
  let B := UniversalEnvelopingAlgebra ℂ h
  let φ : A →ₐ[ℂ] B := UniversalEnvelopingAlgebra.lift ℂ
    ((UniversalEnvelopingAlgebra.ι ℂ).comp s)
  have he : (UniversalEnvelopingAlgebra.lift ℂ (σ.comp e)).comp φ =
      UniversalEnvelopingAlgebra.lift ℂ σ := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    change UniversalEnvelopingAlgebra.lift ℂ (σ.comp e)
      (φ (UniversalEnvelopingAlgebra.ι ℂ X)) =
        UniversalEnvelopingAlgebra.lift ℂ σ (UniversalEnvelopingAlgebra.ι ℂ X)
    have hφ : φ (UniversalEnvelopingAlgebra.ι ℂ X) =
        UniversalEnvelopingAlgebra.ι ℂ (s X) :=
      UniversalEnvelopingAlgebra.lift_ι_apply ℂ _ X
    rw [hφ, UniversalEnvelopingAlgebra.lift_ι_apply,
      UniversalEnvelopingAlgebra.lift_ι_apply]
    exact congrArg σ (hs X)
  let MA := Module.compHom V (UniversalEnvelopingAlgebra.lift ℂ σ).toRingHom
  let MB := Module.compHom V
    (UniversalEnvelopingAlgebra.lift ℂ (σ.comp e)).toRingHom
  let := MA
  let : Module.Finite A V := hσ
  let f : @LinearMap A B _ _ φ.toRingHom V V _ _ MA MB :=
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun a v ↦ by
        change (UniversalEnvelopingAlgebra.lift ℂ σ a) v =
          (UniversalEnvelopingAlgebra.lift ℂ (σ.comp e) (φ a)) v
        exact congrArg (fun T : Module.End ℂ V ↦ T v) (DFunLike.congr_fun he a).symm }
  exact Module.Finite.of_surjective f Function.surjective_id

/-- In particular, finite generation is invariant under Lie isomorphisms. -/
theorem isFinitelyGeneratedLieAction_comp_lieEquiv
    (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V) (e : h ≃ₗ⁅ℂ⁆ g)
    (hσ : IsFinitelyGeneratedLieAction σ) :
    IsFinitelyGeneratedLieAction (σ.comp e.toLieHom) :=
  isFinitelyGeneratedLieAction_comp_split σ e.toLieHom e.symm.toLieHom e.apply_symm_apply hσ

end ClassicalFPP

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] {P : HarishChandraPair K g}
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- A Lie endomorphism of a pair inducing the identity on the group
acts on the category of joint representations by pullback. -/
theorem IsGKModule.comp_lieHom (h : IsGKModule P ρ σ)
    (e : g →ₗ⁅ℂ⁆ g)
    (he : ∀ Y, e (P.embedding Y) = P.embedding Y)
    (hc : ∀ k X, e (P.adjoint k X) = P.adjoint k (e X)) :
    IsGKModule P ρ (σ.comp e) := by
  refine ⟨h.1, fun k X v ↦ ?_, fun Y ↦ ?_⟩
  · change ρ k (σ (e X) v) = σ (e (P.adjoint k X)) (ρ k v)
    rw [hc]
    exact h.2.1 k (e X) v
  · change P.group.HasDifferential ρ Y (σ (e (P.embedding Y)))
    rw [he]
    exact h.2.2 Y

/-- An automorphism fixing the compact group preserves Harish–Chandra modules. -/
theorem IsHarishChandraModule.comp_lieEquiv (h : IsHarishChandraModule P ρ σ)
    (e : g ≃ₗ⁅ℂ⁆ g)
    (he : ∀ Y, e (P.embedding Y) = P.embedding Y)
    (hc : ∀ k X, e (P.adjoint k X) = P.adjoint k (e X)) :
    IsHarishChandraModule P ρ (σ.comp e.toLieHom) :=
  ⟨h.1.comp_lieHom e.toLieHom he hc, h.2.1,
    ClassicalFPP.isFinitelyGeneratedLieAction_comp_lieEquiv σ e h.2.2⟩

end Langlands.RealCoveringGroups
