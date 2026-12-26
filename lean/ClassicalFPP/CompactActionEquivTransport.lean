import ClassicalFPP.CompactInductionMaps
import ClassicalFPP.RetainedSmoothLocallyFiniteDifferential

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 100000

open Representation Langlands.RealCoveringGroups
open scoped ContDiff Manifold

namespace ClassicalFPP.CompactSections

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance transportReal (X : Type*) [AddCommGroup X] [Module ℂ X] :
    Module ℝ X := Module.restrictScalars ℝ ℂ X

private local instance transportTower (X : Type*) [AddCommGroup X] [Module ℂ X] :
    IsScalarTower ℝ ℂ X := IsScalarTower.restrictScalars ℝ ℂ X

variable {C D K E H U V g B : Type*} [Group C] [Group D] [Group K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {IK : ModelWithCorners ℝ E H} [TopologicalSpace K] [ChartedSpace H K]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [LieRing g] [LieAlgebra ℂ g]

private local instance transportPartGroup {X : Type*} [AddCommGroup X] [Module ℂ X]
    (ρ : Representation ℂ K X) : AddCommGroup (smoothLocallyFinitePart IK ρ).toSubmodule :=
  Submodule.addCommGroup (R := ℂ) _

variable (i : C →* K) (j : D →* K) (ρ : Representation ℂ C U) (η : Representation ℂ D V)

local notation "S" => smoothLocallyFinitePart IK (coind i ρ)
local notation "T" => smoothLocallyFinitePart IK (coind j η)

/-- A compact equivalence compatible with coefficient evaluation transports the full induced Lie action. -/
theorem exists_compactLieAction_of_equiv
    (F : Representation.Equiv (S).toRepresentation (T).toRepresentation)
    (q : U →ₗ[ℂ] V) (hF : ∀ v, (F v).val.val 1 = q (v.val.val 1))
    (α : Representation ℂ K g) (a : B → g) (b : GroupLieAlgebra IK K → g)
    (δρ : B → Module.End ℂ U) (δη : B → Module.End ℂ V)
    (hq : ∀ Y u, q (δρ Y u) = δη Y (q u))
    (σ : g →ₗ⁅ℂ⁆ Module.End ℂ (S).toSubmodule)
    (hCov : ∀ k X v, (S).toRepresentation k (σ X v) =
      σ (α k X) ((S).toRepresentation k v))
    (hK : ∀ Z, σ (b Z) = smoothLocallyFiniteDifferential
      (isSmoothLocallyFinite_smoothLocallyFinitePart (I := IK) (coind i ρ)) Z)
    (hP : ∀ Y v, (σ (a Y) v).val.val 1 = δρ Y (v.val.val 1)) :
    ∃ τ : g →ₗ⁅ℂ⁆ Module.End ℂ (T).toSubmodule,
      (∀ k X v, (T).toRepresentation k (τ X v) =
        τ (α k X) ((T).toRepresentation k v)) ∧
      (∀ Z, τ (b Z) = smoothLocallyFiniteDifferential
        (isSmoothLocallyFinite_smoothLocallyFinitePart (I := IK) (coind j η)) Z) ∧
      (∀ Y v, (τ (a Y) v).val.val 1 = δη Y (v.val.val 1)) ∧
      (∀ X v, F (σ X v) = τ X (F v)) := by
  let τ := F.toLinearEquiv.lieConj.toLieHom.comp σ
  refine ⟨τ, ?_, ?_, ?_, ?_⟩
  · intro k X v
    change (T).toRepresentation k (F (σ X (F.symm v))) =
      F (σ (α k X) (F.symm ((T).toRepresentation k v)))
    have he (w : (S).toSubmodule) : F ((S).toRepresentation k w) = (T).toRepresentation k (F w) :=
      F.toIntertwiningMap.isIntertwining (S).toRepresentation (T).toRepresentation k w
    have hi (w : (T).toSubmodule) : F.symm ((T).toRepresentation k w) =
        (S).toRepresentation k (F.symm w) :=
      F.symm.toIntertwiningMap.isIntertwining (T).toRepresentation (S).toRepresentation k w
    exact (he _).symm.trans ((congrArg (fun w ↦ F w) (hCov k X (F.symm v))).trans
      (congrArg (fun w ↦ F (σ (α k X) w)) (hi v).symm))
  · intro Z
    apply LinearMap.ext
    intro v
    change F (σ (b Z) (F.symm v)) = _
    rw [hK]
    have hn := smoothLocallyFiniteDifferential_natural
      (isSmoothLocallyFinite_smoothLocallyFinitePart (I := IK) (coind i ρ))
      (isSmoothLocallyFinite_smoothLocallyFinitePart (I := IK) (coind j η))
      F.toIntertwiningMap Z (F.symm v)
    exact hn.trans (congrArg
      (smoothLocallyFiniteDifferential
        (isSmoothLocallyFinite_smoothLocallyFinitePart (I := IK) (coind j η)) Z)
      (F.toLinearEquiv.apply_symm_apply v))
  · intro Y v
    change (F (σ (a Y) (F.symm v))).val.val 1 = _
    rw [hF, hP, hq]
    have hv := hF (F.symm v)
    have hi : F (F.symm v) = v := F.toLinearEquiv.apply_symm_apply v
    rw [hi] at hv
    exact congrArg (fun w ↦ δη Y w) hv.symm
  · intro X v
    change F (σ X v) = F (σ X (F.symm (F v)))
    have hi := F.toLinearEquiv.symm_apply_apply v
    change F.symm (F v) = v at hi
    exact congrArg (fun w ↦ F (σ X w)) hi.symm

end ClassicalFPP.CompactSections
