import SharedGK.Modules.Basic
import ClassicalFPP.SmoothPartIntertwiner
import ClassicalFPP.CoinducedDomainEquiv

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

/-- Change of inducing group with both original inducing homomorphisms retained explicitly. -/
def coinducedCompatibleDomainEquiv (e : C ≃* D) (i : C →* K) (j : D →* K)
    (h : j.comp e.toMonoidHom = i) (ρ : Representation ℂ D V) :
    Representation.Equiv (coind i (ρ.comp e.toMonoidHom)) (coind j ρ) := by
  have hp (c : C) : j (e c) = i c := DFunLike.congr_fun h c
  refine Representation.Equiv.mk
    { toFun := fun f ↦ ⟨f.val, fun d k ↦ by
        have hf := f.property (e.symm d) k
        change f.val (i (e.symm d) * k) = ρ (e (e.symm d)) (f.val k) at hf
        rw [← hp, MulEquiv.apply_symm_apply] at hf
        exact hf⟩
      invFun := fun f ↦ ⟨f.val, fun c k ↦ by
        have hf := f.property (e c) k
        rw [hp] at hf
        exact hf⟩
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

private local instance compatiblePartGroup {X : Type*} [AddCommGroup X] [Module ℂ X]
    (τ : Representation ℂ K X) : AddCommGroup (smoothLocallyFinitePart IK τ).toSubmodule :=
  Submodule.addCommGroup (R := ℂ) _

/-- The compatible change of inducing group on the original smooth compact function spaces. -/
def compactInducedCompatibleDomainEquiv (e : C ≃* D) (i : C →* K) (j : D →* K)
    (h : j.comp e.toMonoidHom = i) (ρ : Representation ℂ D V) :
    Representation.Equiv
      (smoothLocallyFinitePart IK (coind i (ρ.comp e.toMonoidHom))).toRepresentation
      (smoothLocallyFinitePart IK (coind j ρ)).toRepresentation := by
  let a := coinducedCompatibleDomainEquiv e i j h ρ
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

theorem compactInducedCompatibleDomainEquiv_apply (e : C ≃* D) (i : C →* K) (j : D →* K)
    (h : j.comp e.toMonoidHom = i) (ρ : Representation ℂ D V)
    (f : (smoothLocallyFinitePart IK (coind i (ρ.comp e.toMonoidHom))).toSubmodule) (k : K) :
    (compactInducedCompatibleDomainEquiv (IK := IK) e i j h ρ f).val.val k = f.val.val k := rfl

end ClassicalFPP.CompactSections
