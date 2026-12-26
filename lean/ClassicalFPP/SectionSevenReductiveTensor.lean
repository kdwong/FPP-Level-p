import ClassicalFPP.SectionSevenDerivedPositive
import ClassicalFPP.SectionSevenTensorCenter
import ClassicalFPP.SectionSevenTensorHighest

/-! Highest tensors for reductive compact Lie algebras. The centre
acts on the two generated submodules by the original characters. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.RootData
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2500
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [HasCentralRadical ℂ g]
  (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]

local notation "S" => derivedSeries ℂ g 1
local notation "b" => h.comap (S).incl
local notation "i" => PositiveCartan.derivedCartanIncl h
local instance : (b).IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries h
local instance : IsKilling ℂ S := isKilling_derivedSeries

variable {M E : Type} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
  [LieRingModule g M] [LieModule ℂ g M]
  [AddCommGroup E] [Module ℂ E] [LieRingModule g E] [LieModule ℂ g E]

theorem reductive_tensor (H : h) (C : PositiveCartan S) (j : C.h →ₗ[ℂ] h)
    (hj : ∀ Y : C.h, (j Y : g) = ((Y : S) : g))
    (hsum : ∀ Y : h, ∃ (T : h) (X : C.h), (T : g) ∈ center ℂ g ∧ Y = T + j X)
    (hp : (positiveRootSubalgebra h H).toSubmodule =
      (positiveRootSubalgebra C.h C.positiveElement).toSubmodule.map (S).incl.toLinearMap)
    {χ ν : Module.Dual ℂ h} {v : M} (hv : IsHighestWeightVector h (positiveRootSubalgebra h H) χ v)
    {u : E} (hu : u ≠ 0) (hw : ∀ Y : h, ⁅(Y : g), u⁆ = ν Y • u)
    (hr : RaisingRelations C (χ.comp j) u) :
    ∃ t : M ⊗[ℂ] E, IsHighestWeightVector h (positiveRootSubalgebra h H) (χ + ν) t := by
  have hχ (Y : h) : ⁅(Y : g), v⁆ = χ Y • v := (LieModule.mem_weightSpace _ _).mp hv.2.1 Y
  have hv' : IsHighestWeightVector C.h (positiveRootSubalgebra C.h C.positiveElement)
      (χ.comp j) v := by
    refine ⟨hv.1, (LieModule.mem_weightSpace _ _).mpr ?_, ?_⟩
    · intro Y
      change ⁅((Y : S) : g), v⁆ = χ (j Y) • v
      rw [← hj, hχ]
    intro X hX
    apply hv.2.2 (X : g)
    change (X : g) ∈ (positiveRootSubalgebra h H).toSubmodule
    rw [hp]
    exact ⟨X,hX,rfl⟩
  have hw' (Y : C.h) : ⁅(Y : S), u⁆ = (ν.comp j) Y • u := by
    change ⁅((Y : S) : g), u⁆ = ν (j Y) • u
    rw [← hj, hw]
  obtain ⟨t,ht⟩ := highest_tensor_in_spans (C := C) hv' hu hw' hr
  let W := LieSubmodule.lieSpan ℂ (S) {v}
  let Z := LieSubmodule.lieSpan ℂ (S) {u}
  let f := tensorInclusion (S) W Z
  refine ⟨f t, fun hz ↦ ht.1 (tensorInclusion_injective (S) W Z (hz.trans f.map_zero.symm)),
    (LieModule.mem_weightSpace _ _).mpr ?_, ?_⟩
  · intro Y
    obtain ⟨T,X,hT,rfl⟩ := hsum Y
    have hc : ⁅(T : g), f t⁆ = (χ + ν) T • f t :=
      tensorInclusion_center (S) hT (hχ T) (hw T) t
    have hd : ⁅(j X : g), f t⁆ = (χ + ν) (j X) • f t := by
      have hxt : ⁅(X : S), t⁆ = (χ + ν) (j X) • t :=
        (LieModule.mem_weightSpace _ _).mp ht.2.1 X
      rw [hj, tensorInclusion_lie (S) W Z, hxt, map_smul]
    change ⁅(T : g) + (j X : g), f t⁆ = (χ + ν) (T + j X) • f t
    rw [add_lie,hc,hd,map_add,add_smul]
  intro Y hY
  change Y ∈ (positiveRootSubalgebra h H).toSubmodule at hY
  rw [hp] at hY
  obtain ⟨X,hX,rfl⟩ := hY
  change ⁅(X : g), tensorInclusion (S) W Z t⁆ = 0
  rw [tensorInclusion_lie,ht.2.2 X hX,map_zero]

end ClassicalFPP.SectionSeven
