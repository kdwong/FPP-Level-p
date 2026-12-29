import SharedGK.Modules.Basic
import ClassicalFPP.RelativeEnvelopingInduction
import ClassicalFPP.RelativeLieChainNaturality

noncomputable section

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

attribute [local instance 100] LieRing.ofAssociativeRing

local instance envelopingLieMapChainsAddGroup {W V : Type*}
    [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V] (n : ℕ) :
    AddCommGroup (Chains W V n) := TensorProduct.addCommGroup

variable {g g' : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing g'] [LieAlgebra ℂ g']
  (j : g →ₗ⁅ℂ⁆ g') (H : LieSubalgebra ℂ g) (H' : LieSubalgebra ℂ g')
  (hH : H.toSubmodule ≤ H'.toSubmodule.comap j.toLinearMap)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "U'" => UniversalEnvelopingAlgebra ℂ g'
local notation "F" => TauCeti.UniversalEnvelopingAlgebra.map ℂ j
local notation "b" => LieHom.toLinearMap (LieAlgebra.ad ℂ g)
local notation "b'" => LieHom.toLinearMap (LieAlgebra.ad ℂ g')
local notation "R" => RelativeChains envelopingChainAction (b) H.toSubmodule
local notation "R'" => RelativeChains envelopingChainAction (b') H'.toSubmodule
local notation "q" => fun n ↦ Submodule.mkQ (relativeChainRelations envelopingChainAction (b) H.toSubmodule n)
local notation "q'" => fun n ↦ Submodule.mkQ (relativeChainRelations envelopingChainAction (b') H'.toSubmodule n)
local notation "E" => relativeEnvelopingInducedEquiv H
local notation "E'" => relativeEnvelopingInducedEquiv H'

private theorem envelopingLieMap_action (x : g) (u : U) :
    (F) (envelopingChainAction x u) = envelopingChainAction (j x) ((F) u) := by
  simp only [envelopingChainAction_apply, map_neg, map_mul,
    TauCeti.UniversalEnvelopingAlgebra.map_ι]

/-- A Lie morphism induces the actual map on relative enveloping chains. -/
def relativeEnvelopingLieMap (n : ℕ) : R n →ₗ[ℂ] R' n :=
  mapRelativeChains envelopingChainAction (b) envelopingChainAction (b')
    j.toLinearMap (F).toLinearMap j.map_lie (envelopingLieMap_action j)
    H.toSubmodule H'.toSubmodule hH n

local notation "r" => relativeEnvelopingLieMap j H H' hH

theorem relativeEnvelopingLieMap_projection (n : ℕ) (w : ⋀[ℂ]^n g) (u : U) :
    r n (q n (w ⊗ₜ[ℂ] u)) =
      q' n (exteriorPower.map n j.toLinearMap w ⊗ₜ[ℂ] (F) u) := rfl

/-- In induced coordinates the map uses the exterior map of the Lie
morphism and the functorial map of universal enveloping algebras. -/
def relativeInducedLieMap (n : ℕ) :
    compactLieInducedModule H (relativeExteriorAction H n) →ₗ[ℂ]
      compactLieInducedModule H' (relativeExteriorAction H' n) :=
  (E' n).toLinearMap.comp ((r n).comp (E n).symm.toLinearMap)

local notation "f" => relativeInducedLieMap j H H' hH

private abbrev inducedLieProjection {k : Type*} [LieRing k] [LieAlgebra ℂ k]
    (L : LieSubalgebra ℂ k) (n : ℕ) :=
  LinearMap.restrictScalars ℂ (Submodule.mkQ (compactLieInductionRelations L (relativeExteriorAction L n)))

theorem relativeInducedLieMap_projection (n : ℕ) (w : ⋀[ℂ]^n g) (u : U) :
    f n (inducedLieProjection H n
      (u ⊗ₜ[ℂ] exteriorPower.map n H.toSubmodule.mkQ w)) =
      inducedLieProjection H' n
        ((F) u ⊗ₜ[ℂ] exteriorPower.map n H'.toSubmodule.mkQ (exteriorPower.map n j.toLinearMap w)) := by
  change E' n (r n ((E n).symm _)) = _
  rw [← relativeEnvelopingInducedEquiv_mkQ H n w u, LinearEquiv.symm_apply_apply,
    relativeEnvelopingLieMap_projection, relativeEnvelopingInducedEquiv_mkQ]

/-- The canonical map in induced coordinates commutes with the actual
standard relative differentials. -/
theorem relativeInducedLieMap_boundary (n : ℕ) :
    (f n).comp ((relativeInductionBoundary H n).restrictScalars ℂ) =
      ((relativeInductionBoundary H' n).restrictScalars ℂ).comp (f (n + 1)) := by
  have hn := relativeBoundary_natural envelopingChainAction (b) envelopingChainAction (b')
    j.toLinearMap (F).toLinearMap j.map_lie (envelopingLieMap_action j)
    (fun x y ↦ (lie_skew y x).symm) (fun x y ↦ (lie_skew y x).symm)
    H.toSubmodule H'.toSubmodule hH envelopingChainAction_compatible leibniz_lie
    envelopingChainAction_compatible leibniz_lie n
  apply LinearMap.ext
  intro v
  obtain ⟨z, rfl⟩ := (E (n + 1)).surjective v
  simp only [relativeInducedLieMap, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
    LinearEquiv.coe_coe, relativeInductionBoundary_inducedEquiv, LinearEquiv.symm_apply_apply]
  exact congrArg (E' n) (LinearMap.congr_fun hn z)

private theorem inducedLieProjection_smul {k : Type*} [LieRing k] [LieAlgebra ℂ k]
    (L : LieSubalgebra ℂ k) (n : ℕ) (a u : UniversalEnvelopingAlgebra ℂ k)
    (w : ⋀[ℂ]^n (k ⧸ L.toSubmodule)) :
    a • inducedLieProjection L n (u ⊗ₜ[ℂ] w) =
      inducedLieProjection L n ((a * u) ⊗ₜ[ℂ] w) := by
  change a • (compactLieInductionRelations L (relativeExteriorAction L n)).mkQ (u ⊗ₜ[ℂ] w) = _
  rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul]
  rfl

/-- The canonical map is semilinear for the functorial enveloping-algebra map. -/
theorem relativeInducedLieMap_smul (n : ℕ) (a : U)
    (v : compactLieInducedModule H (relativeExteriorAction H n)) :
    f n (a • v) = (F) a • f n v := by
  obtain ⟨z, rfl⟩ := (E n).surjective v
  obtain ⟨t, rfl⟩ := (relativeChainRelations envelopingChainAction (b) H.toSubmodule n).mkQ_surjective z
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, smul_zero]
  | add t s ht hs => simp only [map_add, smul_add, ht, hs]
  | tmul w u =>
    rw [relativeEnvelopingInducedEquiv_mkQ]
    rw [inducedLieProjection_smul, relativeInducedLieMap_projection,
      relativeInducedLieMap_projection, inducedLieProjection_smul, map_mul]

/-- The functorial enveloping-algebra map preserves the scalar augmentation. -/
theorem envelopingAugmentation_lieMap (u : U) :
    envelopingAugmentation ((F) u) = envelopingAugmentation u := by
  have he : (envelopingAugmentation (g := g')).comp (F) = envelopingAugmentation (g := g) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change envelopingAugmentation ((F) (UniversalEnvelopingAlgebra.ι ℂ x)) =
      envelopingAugmentation (UniversalEnvelopingAlgebra.ι ℂ x)
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, envelopingAugmentation_ι, envelopingAugmentation_ι]
  exact congrArg (fun k ↦ k u) he

/-- The canonical standard relative map preserves its actual augmentation. -/
theorem relativeInducedLieMap_augmentation :
    (relativeInductionAugmentation H').comp (f 0) = relativeInductionAugmentation H := by
  apply LinearMap.ext
  intro v
  obtain ⟨z, rfl⟩ := (E 0).surjective v
  simp only [relativeInducedLieMap, relativeInductionAugmentation, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  obtain ⟨t, rfl⟩ := (relativeChainRelations envelopingChainAction (b) H.toSubmodule 0).mkQ_surjective z
  have he : (relativeEnvelopingAugmentation H').comp ((r 0).comp (q 0)) =
      (relativeEnvelopingAugmentation H).comp (q 0) := by
    apply chainMap_ext
    intro w u
    simp only [LinearMap.comp_apply, relativeEnvelopingLieMap_projection,
      exteriorPower.map_apply_ιMulti, relativeEnvelopingAugmentation_mkQ,
      envelopingZeroChainEquiv_apply, envelopingAugmentation_lieMap]
  exact LinearMap.congr_fun he t

end ClassicalFPP.LieCochain
