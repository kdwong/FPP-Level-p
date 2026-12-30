import SharedGK.Modules.Basic
import ClassicalFPP.SmoothPartIntertwiner
import ClassicalFPP.CompactInductionMaps
import ClassicalFPP.RetainedCoinducedTransitivity

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Representation Langlands.RealCoveringGroups
open scoped Manifold ContDiff

namespace ClassicalFPP.CompactSections

private local instance transitivityModuleReal (X : Type*) [AddCommGroup X] [Module ℂ X] :
    Module ℝ X := Module.restrictScalars ℝ ℂ X

private local instance transitivityScalarTower (X : Type*) [AddCommGroup X] [Module ℂ X] :
    IsScalarTower ℝ ℂ X := IsScalarTower.restrictScalars ℝ ℂ X

private local instance transitivityPartGroup
    {E H G X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [Group G] [TopologicalSpace G] [ChartedSpace H G]
    [AddCommGroup X] [Module ℂ X] (σ : Representation ℂ G X) :
    AddCommGroup (smoothLocallyFinitePart I σ).toSubmodule :=
  Submodule.addCommGroup (R := ℂ) _

private def factorThroughSmoothPart
    {E H G X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [Group G] [TopologicalSpace G] [ChartedSpace H G]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {σ : Representation ℂ G X} {τ : Representation ℂ G Y}
    (hσ : IsSmoothLocallyFinite (I := I) σ) (F : Representation.IntertwiningMap σ τ) :
    Representation.IntertwiningMap σ (smoothLocallyFinitePart I τ).toRepresentation :=
  ⟨F.toLinearMap.codRestrict _ (fun v ↦ by
    apply map_mem_smoothLocallyFinitePart (I := I) F
    obtain ⟨S, hv, hS, hs⟩ := hσ v
    exact ⟨S, hv, hS, (show IsSmoothFiniteRepresentation (I := I) hS (S).toRepresentation from
      smoothFiniteRepresentation_change_realScalars hS (S).toRepresentation hs)⟩),
    fun g ↦ by ext v; exact F.isIntertwining σ τ g v⟩

variable {C D K ED HD EK HK V : Type*} [Group C]
  [Group D] [TopologicalSpace D] [NormedAddCommGroup ED] [NormedSpace ℝ ED]
  [TopologicalSpace HD] {ID : ModelWithCorners ℝ ED HD} [ChartedSpace HD D]
  [Group K] [TopologicalSpace K] [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK} [ChartedSpace HK K]
  [AddCommGroup V] [Module ℂ V]
  (i : C →* D) (j : D →* K) (ρ : Representation ℂ C V)

local notation "T" => smoothLocallyFinitePart ID (coind i ρ)
local notation "S" => smoothLocallyFinitePart IK (coind (j.comp i) ρ)
local notation "U" => smoothLocallyFinitePart IK (coind j (T).toRepresentation)

private def transitivityForward : Representation.IntertwiningMap (U).toRepresentation (S).toRepresentation := by
  let inc : Representation.IntertwiningMap (T).toRepresentation (coind i ρ) :=
    ⟨(T).toSubmodule.subtype, fun _ ↦ by ext; rfl⟩
  exact ClassicalFPP.smoothPartIntertwiner IK
    ((coinducedTransitivity i j ρ).toIntertwiningMap.comp (coindMap j inc))

private def transitivityBackward (hj : ContMDiff ID IK ∞ j) :
    Representation.IntertwiningMap (S).toRepresentation (U).toRepresentation := by
  let inc : Representation.IntertwiningMap (S).toRepresentation (coind (j.comp i) ρ) :=
    ⟨(S).toSubmodule.subtype, fun _ ↦ by ext; rfl⟩
  let q : Representation.IntertwiningMap (((S).toRepresentation.comp j).comp i) ρ :=
    coinducedIntertwiningEquiv (j.comp i) (S).toRepresentation ρ inc
  let a := (coinducedIntertwiningEquiv i ((S).toRepresentation.comp j) ρ).symm q
  have hs := isSmoothLocallyFinite_smoothLocallyFinitePart (I := IK) (coind (j.comp i) ρ)
  let a' := factorThroughSmoothPart (I := ID) (hs.comp j hj) a
  exact factorThroughSmoothPart (I := IK) hs
    ((coinducedIntertwiningEquiv j (S).toRepresentation (T).toRepresentation).symm a')

private theorem transitivityBackward_apply (hj : ContMDiff ID IK ∞ j)
    (f : (S).toSubmodule) (k : K) (d : D) :
    ((transitivityBackward (ID := ID) (IK := IK) i j ρ hj f).val.val k).val.val d =
      f.val.val (j d * k) := by
  change f.val.val ((1 * j d) * k) = f.val.val (j d * k)
  rw [one_mul]

/-- Transitivity on the original smooth locally finite equivariant-function spaces. -/
def compactInducedTransitivity (hj : ContMDiff ID IK ∞ j) :
    Representation.Equiv (U).toRepresentation (S).toRepresentation := by
  let F := transitivityForward (ID := ID) (IK := IK) i j ρ
  let G := transitivityBackward (ID := ID) (IK := IK) i j ρ hj
  have hGF : Function.LeftInverse G F := by
    intro f
    apply Subtype.ext
    apply Subtype.ext
    funext k
    apply Subtype.ext
    apply Subtype.ext
    funext d
    change ((G (F f)).val.val k).val.val d = (f.val.val k).val.val d
    rw [transitivityBackward_apply]
    change (f.val.val (j d * k)).val.val 1 = (f.val.val k).val.val d
    have h := congrArg (fun v : (T).toSubmodule ↦ v.val.val 1) (f.val.property d k)
    change (f.val.val (j d * k)).val.val 1 = (f.val.val k).val.val (1 * d) at h
    simpa only [one_mul] using h
  have hFG : Function.RightInverse G F := by
    intro f
    apply Subtype.ext
    apply Subtype.ext
    funext k
    change ((G f).val.val k).val.val 1 = f.val.val k
    rw [transitivityBackward_apply, map_one, one_mul]
  exact Representation.Equiv.mk
    { toFun := F, invFun := G, left_inv := hGF, right_inv := hFG,
      map_add' := F.toLinearMap.map_add, map_smul' := F.toLinearMap.map_smul }
    F.isIntertwining'

@[simp]
theorem compactInducedTransitivity_apply (hj : ContMDiff ID IK ∞ j)
    (f : (U).toSubmodule) (k : K) :
    (compactInducedTransitivity (ID := ID) (IK := IK) i j ρ hj f).val.val k =
      (f.val.val k).val.val 1 := rfl

@[simp]
theorem compactInducedTransitivity_symm_apply (hj : ContMDiff ID IK ∞ j)
    (f : (S).toSubmodule) (k : K) (d : D) :
    (((compactInducedTransitivity (ID := ID) (IK := IK) i j ρ hj).symm f).val.val k).val.val d =
      f.val.val (j d * k) :=
  transitivityBackward_apply i j ρ hj f k d

/-- The transitivity isomorphism commutes with every inducing coefficient intertwiner. -/
theorem compactInducedTransitivity_natural
    {W : Type*} [AddCommGroup W] [Module ℂ W] (τ : Representation ℂ C W)
    (hj : ContMDiff ID IK ∞ j) (F : Representation.IntertwiningMap ρ τ) (f : (U).toSubmodule) :
    compactInducedTransitivity (ID := ID) (IK := IK) i j τ hj
      (compactInducedMap (I := IK) j (T).toRepresentation
        (smoothLocallyFinitePart ID (coind i τ)).toRepresentation
        (compactInducedMap (I := ID) i ρ τ F) f) =
      compactInducedMap (I := IK) (j.comp i) ρ τ F
        (compactInducedTransitivity (ID := ID) (IK := IK) i j ρ hj f) := by
  apply Subtype.ext
  apply Subtype.ext
  funext k
  rfl

end ClassicalFPP.CompactSections
