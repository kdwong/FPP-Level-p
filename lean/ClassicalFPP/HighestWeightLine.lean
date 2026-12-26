import ClassicalFPP.HighestLineOfSimple
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HighestWeightVector
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NegativeRootPBWBasis

/-! The highest-weight space is the highest line, by the existing negative-generation theorem. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical BigOperators

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

/-- In an irreducible highest-weight representation, the highest-weight
space is the span of its prescribed highest vector. -/
theorem highestWeight_weightSpace_eq_span
    {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [IsKilling ℂ g]
    [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [LieModule.IsIrreducible ℂ g V]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H : h)
    (hregular : ∀ α : h.root, (α.1 H).re ≠ 0)
    (χ : Module.Dual ℂ h) (v : V)
    (hv : IsHighestWeightVector h (positiveRootSubalgebra h H) χ v) :
    (LieModule.weightSpace V (χ : h → ℂ)).toSubmodule = ℂ ∙ v := by
  let n := positiveRootSubalgebra h (-H)
  let b := nonnegativeRootSubalgebra h H
  obtain ⟨r, B, weights, hnegative, hweights⟩ := exists_negativeRootSubalgebra_weight_basis h H
  let α := fun i : Fin r ↦ -(weights i H)
  have hα (i : Fin r) : 0 < (α i).re := by
    simpa only [α, Complex.neg_re] using neg_pos.mpr (hnegative i)
  have hn : n.toSubmodule ≤
      ⨆ i : Fin r, (LieModule.toEnd ℂ g g H.val).eigenspace (-α i) := by
    intro X hX
    let x : n := ⟨X, hX⟩
    have he : X = ∑ i, B.repr x i • (B i : g) := by
      simpa only [map_sum, map_smul, LieHom.coe_toLinearMap, LieSubalgebra.coe_incl] using
        (congrArg n.incl.toLinearMap (B.sum_repr x)).symm
    rw [he]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    apply Submodule.mem_iSup_of_mem i
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅H.val, (B i : g)⁆ = (-α i) • (B i : g)
    simpa only [α, neg_neg] using hweights i H
  have hreg (a : Module.Dual ℂ h) (ha : rootSpace h (a : h → ℂ) ≠ ⊥)
      (he : (a H).re = 0) : a = 0 := by
    by_contra hz
    let aw : LieModule.Weight ℂ h g := ⟨a, ha⟩
    exact hregular ⟨aw, by simpa [LieSubalgebra.root] using
      (show aw.IsNonZero from fun he ↦ hz (DFunLike.coe_injective he))⟩ he
  have hb (Y : g) (hY : Y ∈ b) : ∃ c : ℂ, ⁅Y, v⁆ = c • v := by
    have hs := nonnegative_rootSubalgebra_eq_cartan_sup_positive h H hreg
    have hY' : Y ∈ b.toSubmodule := hY
    rw [hs] at hY'
    obtain ⟨A, hA, Z, hZ, hAZ⟩ := Submodule.mem_sup.mp hY'
    have hAv := (LieModule.mem_weightSpace _ _).mp hv.2.1 ⟨A, hA⟩
    change ⁅A, v⁆ = χ ⟨A, hA⟩ • v at hAv
    exact ⟨χ ⟨A, hA⟩, by rw [← hAZ, add_lie, hAv, hv.2.2 Z hZ, add_zero]⟩
  have hHv := (LieModule.mem_weightSpace _ _).mp hv.2.1 H
  change ⁅H.val, v⁆ = χ H • v at hHv
  have hline := eigenspace_eq_span_of_simple n b
    (negative_sup_nonnegative_rootSubalgebra_eq_top h H) H.val α hα hn
    (χ H) v hv.1 hHv hb
  apply le_antisymm
  · intro w hw
    rw [← hline]
    exact Module.End.mem_eigenspace_iff.mpr ((LieModule.mem_weightSpace _ _).mp hw H)
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv.2.1)

end ClassicalFPP
