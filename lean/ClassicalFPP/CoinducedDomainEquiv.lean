import SharedGK.Modules.Basic
import ClassicalFPP.SmoothPartIntertwiner
import ClassicalFPP.CompactInductionMaps

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 100000

open Representation Langlands.RealCoveringGroups
open scoped Manifold ContDiff

namespace ClassicalFPP.CompactSections

variable {C D K V : Type*} [Group C] [Group D] [Group K]
  [AddCommGroup V] [Module ℂ V]

/-- Changing the inducing group by an isomorphism preserves the original equivariant functions. -/
def coinducedDomainEquiv (e : C ≃* D) (i : D →* K) (ρ : Representation ℂ D V) :
    Representation.Equiv (coind (i.comp e.toMonoidHom) (ρ.comp e.toMonoidHom)) (coind i ρ) := by
  refine Representation.Equiv.mk
    { toFun := fun f ↦ ⟨f.val, fun d k ↦ by
        have h := f.property (e.symm d) k
        change f.val (i (e (e.symm d)) * k) = ρ (e (e.symm d)) (f.val k) at h
        simpa only [MulEquiv.apply_symm_apply] using h⟩
      invFun := fun f ↦ ⟨f.val, fun c k ↦ f.property (e c) k⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl } ?_
  intro k
  ext f x
  rfl

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {IK : ModelWithCorners ℝ E H}
  [TopologicalSpace K] [ChartedSpace H K]

private local instance domainPartGroup {X : Type*} [AddCommGroup X] [Module ℂ X]
    (τ : Representation ℂ K X) :
    AddCommGroup (smoothLocallyFinitePart IK τ).toSubmodule :=
  Submodule.addCommGroup (R := ℂ) _

/-- The same change of inducing group on the original smooth locally finite compact spaces. -/
def compactInducedDomainEquiv (e : C ≃* D) (i : D →* K) (ρ : Representation ℂ D V) :
    Representation.Equiv
      (smoothLocallyFinitePart IK (coind (i.comp e.toMonoidHom) (ρ.comp e.toMonoidHom))).toRepresentation
      (smoothLocallyFinitePart IK (coind i ρ)).toRepresentation := by
  let a := coinducedDomainEquiv e i ρ
  let F := ClassicalFPP.smoothPartIntertwiner IK a.toIntertwiningMap
  let G := ClassicalFPP.smoothPartIntertwiner IK a.symm.toIntertwiningMap
  refine Representation.Equiv.mk
    { toFun := F
      invFun := G
      left_inv := ?_
      right_inv := ?_
      map_add' := F.toLinearMap.map_add
      map_smul' := F.toLinearMap.map_smul } F.isIntertwining'
  · intro f
    apply Subtype.ext
    apply Subtype.ext
    rfl
  · intro f
    apply Subtype.ext
    apply Subtype.ext
    rfl

theorem compactInducedDomainEquiv_apply (e : C ≃* D) (i : D →* K) (ρ : Representation ℂ D V)
    (f : (smoothLocallyFinitePart IK
      (coind (i.comp e.toMonoidHom) (ρ.comp e.toMonoidHom))).toSubmodule) (k : K) :
    (compactInducedDomainEquiv (IK := IK) e i ρ f).val.val k = f.val.val k := rfl

theorem compactInducedDomainEquiv_symm_apply (e : C ≃* D) (i : D →* K) (ρ : Representation ℂ D V)
    (f : (smoothLocallyFinitePart IK (coind i ρ)).toSubmodule) (k : K) :
    ((compactInducedDomainEquiv (IK := IK) e i ρ).symm f).val.val k = f.val.val k := rfl

end ClassicalFPP.CompactSections
