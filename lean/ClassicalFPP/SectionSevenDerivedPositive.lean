import ClassicalFPP.CompactDerivedCoroot

/-! The positive nilpotent subalgebra is unchanged upon passage
to the derived ideal of a reductive Lie algebra. -/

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

open private ClassicalFPP.PositiveCartan.derivedPositive_maps_positive
  from ClassicalFPP.ReductiveHighestWeightOrbit

theorem positive_derived (H : h) (Hₛ : b)
    (e : h.root ≃ (b).root)
    (he : ∀ (α : h.root) (x : b), (e α).1 x = α.1 (i x))
    (heH : ∀ α : h.root, (e α).1 Hₛ = α.1 H) :
    (positiveRootSubalgebra h H).toSubmodule =
      (positiveRootSubalgebra (b) Hₛ).toSubmodule.map (S).incl.toLinearMap := by
  refine le_antisymm ?_ (Submodule.map_le_iff_le_comap.mpr
    (ClassicalFPP.PositiveCartan.derivedPositive_maps_positive h H Hₛ e he heH))
  simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun a ↦ iSup_le fun ha x hx ↦ ?_
  by_cases hzero : rootSpace h (a : h → ℂ) = ⊥
  · rw [hzero, LieSubmodule.bot_toSubmodule, Submodule.mem_bot] at hx
    exact hx.symm ▸ Submodule.zero_mem _
  have hne : (a : h → ℂ) ≠ 0 := by
    intro hz
    rw [show a H = 0 from congrFun hz H] at ha
    exact lt_irrefl (0 : ℝ) ha
  let α : h.root := ⟨⟨a, hzero⟩, by
    simpa only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and] using
      (show (⟨a,hzero⟩ : LieModule.Weight ℂ h g).IsNonZero from hne)⟩
  let X : S := ⟨x, rootSpace_le_derivedSeries h (a : h → ℂ) hne hx⟩
  have ha' : 0 < ((e α).1 Hₛ).re := by rw [heH]; exact ha
  refine ⟨X, Submodule.mem_iSup_of_mem ((e α).1 : Module.Dual ℂ (b))
    (Submodule.mem_iSup_of_mem ha' ?_), rfl⟩
  change X ∈ rootSpace (b) ((e α).1 : b → ℂ)
  have hh : ((e α).1 : b → ℂ) = fun Y ↦ a ⟨Y.1.1,Y.2⟩ := funext (he α)
  rw [hh]
  exact mem_rootSpace_comap_ideal_of_mem h (S) center_sup_derived_toSubmodule a X hx

end ClassicalFPP.SectionSeven
