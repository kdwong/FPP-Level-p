import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HighestWeightLowering
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HighestWeightVector
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexCartanRootSpaces
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootTriangularDecomposition

/-! The existing highest-weight uniqueness theorem for the actual root subalgebras. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups

namespace ClassicalFPP.SectionFive

variable {g V W : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [IsKilling ℂ g]
  [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
  [AddCommGroup W] [Module ℂ W] [LieRingModule g W] [LieModule ℂ g W]

theorem exists_lieModuleEquiv_of_same_root_highestWeight
    [LieModule.IsIrreducible ℂ g V] [LieModule.IsIrreducible ℂ g W]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H : h)
    (hreg : ∀ α : h.root, (α.1 H).re ≠ 0) (χ : Module.Dual ℂ h)
    (v : V) (w : W)
    (hv : IsHighestWeightVector h (positiveRootSubalgebra h H) χ v)
    (hw : IsHighestWeightVector h (positiveRootSubalgebra h H) χ w) :
    ∃ e : V ≃ₗ⁅ℂ,g⁆ W, e v = w := by
  let n := positiveRootSubalgebra h (-H)
  let b := nonnegativeRootSubalgebra h H
  let J := {a : Module.Dual ℂ h // 0 < (a H).re}
  have hn : n.toSubmodule ≤ ⨆ j : J, (LieModule.toEnd ℂ g g (H : g)).eigenspace (-j.val H) := by
    change (⨆ a : Module.Dual ℂ h, ⨆ (_ : 0 < (a (-H)).re),
      rootSpace h (a : h → ℂ)).toSubmodule ≤ _
    simp only [LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun a ↦ iSup_le fun ha ↦ ?_
    let j : J := ⟨-a, by simpa only [map_neg, LinearMap.neg_apply] using ha⟩
    apply le_iSup_of_le j
    intro X hX
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅(H : g), X⁆ = (-j.val H) • X
    have hx := IsKilling.lie_eq_smul_of_mem_rootSpace hX H
    change ⁅(H : g), X⁆ = a H • X at hx
    simpa only [j, LinearMap.neg_apply, neg_neg] using hx
  have hr (a : Module.Dual ℂ h) (ha : rootSpace h (a : h → ℂ) ≠ ⊥)
      (he : (a H).re = 0) : a = 0 := by
    by_contra hz
    let α : LieModule.Weight ℂ h g := ⟨a, ha⟩
    have hα : α.IsNonZero := fun hh ↦ hz (DFunLike.coe_injective hh)
    exact hreg ⟨α, by simpa [LieSubalgebra.root] using hα⟩ he
  have hb (Y : g) (hY : Y ∈ b) : ∃ c : ℂ, ⁅Y, v⁆ = c • v ∧ ⁅Y, w⁆ = c • w := by
    have hsum := nonnegative_rootSubalgebra_eq_cartan_sup_positive h H hr
    have hY' : Y ∈ (nonnegativeRootSubalgebra h H).toSubmodule := hY
    obtain ⟨A, hA, B, hB, he⟩ := Submodule.mem_sup.mp (hsum ▸ hY')
    refine ⟨χ ⟨A, hA⟩, ?_, ?_⟩
    · rw [← he, add_lie, hv.2.2 B hB, add_zero]
      exact (LieModule.mem_weightSpace _ _).mp hv.2.1 ⟨A, hA⟩
    · rw [← he, add_lie, hw.2.2 B hB, add_zero]
      exact (LieModule.mem_weightSpace _ _).mp hw.2.1 ⟨A, hA⟩
  exact exists_lieModuleEquiv_of_same_highestWeight n b
    (negative_sup_nonnegative_rootSubalgebra_eq_top h H) (H : g)
    (fun j : J ↦ j.val H) (fun j ↦ j.property) hn (χ H) v w hv.1 hw.1
    ((LieModule.mem_weightSpace _ _).mp hv.2.1 H) ((LieModule.mem_weightSpace _ _).mp hw.2.1 H) hb

end ClassicalFPP.SectionFive
