import ClassicalFPP.SectionFiveDualIrreducible
import ClassicalFPP.SectionFiveRootPowerEquivalence
import ClassicalFPP.SectionFiveVermaSingularLines
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HighestWeightLowering

/-! Positive-root strings and cyclicity of a lowest vector. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open TauCeti.UniversalEnvelopingAlgebra

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [IsKilling ℂ g]
  [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]

theorem lowest_positive_cyclic [LieModule.IsIrreducible ℂ g V]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H : h)
    (hreg : ∀ α : h.root, (α.1 H).re ≠ 0) (χ : Module.Dual ℂ h) (v : V) (hv : v ≠ 0)
    (hHv : ∀ Y : h, ⁅(Y : g), v⁆ = -(χ Y) • v)
    (hNv : ∀ X : positiveRootSubalgebra h (-H), ⁅(X : g), v⁆ = 0) :
    LieSubmodule.lieSpan ℂ (positiveRootSubalgebra h H) {v} = ⊤ := by
  letI : Module (UniversalEnvelopingAlgebra ℂ g) V := asModule ℂ g V
  letI := isScalarTower_asModule ℂ g V
  letI : SMulCommClass (UniversalEnvelopingAlgebra ℂ g) ℂ V :=
    ⟨fun u c x ↦ (representation ℂ g V u).map_smul c x⟩
  have hr (α : h.root) : (α.1 (-H)).re ≠ 0 := by
    simpa only [map_neg, Complex.neg_re, neg_ne_zero] using hreg α
  have hb (X : nonnegativeRootSubalgebra h (-H)) : ∃ c : ℂ, ⁅(X : g), v⁆ = c • v := by
    simpa only [asModule_ι_smul] using highest_line_borel_stable h (-H) hr (-χ) v
      (fun Y ↦ by simpa only [asModule_ι_smul, LinearMap.neg_apply] using hHv Y)
      (fun X ↦ by simpa only [asModule_ι_smul] using hNv X) X
  apply LieSubmodule.toSubmodule_injective
  exact lieSpan_eq_top_of_complementary_eigenvector _ _
    (by simpa only [neg_neg] using negative_sup_nonnegative_rootSubalgebra_eq_top h (-H))
    v hv (fun X hX ↦ hb ⟨X, hX⟩)

theorem coefficient_dual_positive_cyclic [Module.Finite ℂ V] [LieModule.IsIrreducible ℂ g V]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H : h)
    (hreg : ∀ α : h.root, (α.1 H).re ≠ 0) (χ : Module.Dual ℂ h)
    (l : Module.Dual ℂ V) (hl : l ≠ 0)
    (hH : ∀ (Y : h) (x : V), l ⁅(Y : g), x⁆ = χ Y • l x)
    (hN : ∀ (X : positiveRootSubalgebra h (-H)) (x : V), l ⁅(X : g), x⁆ = 0) :
    LieSubmodule.lieSpan ℂ (positiveRootSubalgebra h H) {l} = ⊤ := by
  haveI := dual_lie_irreducible (k := ℂ) (g := g) (V := V)
  apply lowest_positive_cyclic h H hreg χ l hl
  · intro Y
    ext x
    simp only [Module.Dual.lie_apply, hH, LinearMap.smul_apply, neg_smul, LinearMap.neg_apply]
  · intro X
    ext x
    simp only [Module.Dual.lie_apply, hN, neg_zero, LinearMap.zero_apply]

theorem lowest_root_power_zero [Module.Finite ℂ V]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H : h) (χ : Module.Dual ℂ h)
    (v : V) (hv : v ≠ 0) (hHv : ∀ Y : h, ⁅(Y : g), v⁆ = -(χ Y) • v)
    (hNv : ∀ X : positiveRootSubalgebra h (-H), ⁅(X : g), v⁆ = 0)
    (α : h.root) (hα : 0 < (α.1 H).re) (m : ℕ)
    (hm : χ (IsKilling.coroot α.1) = (m : ℂ))
    (X : g) (hX : X ∈ rootSpace h (α.1 : h → ℂ)) :
    (LieModule.toEnd ℂ g V X ^ (m + 1)) v = 0 := by
  have ha := h.isNonZero_coe_root α
  obtain ⟨T, E, F, ht, hE, hF⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero ha
  have hT : T = (IsKilling.coroot α.1 : g) := ht.h_eq_coroot ha hE hF
  have hneg : F ∈ positiveRootSubalgebra h (-H) := by
    apply LieSubmodule.mem_iSup_of_mem (-(α.1 : Module.Dual ℂ h))
    exact LieSubmodule.mem_iSup_of_mem (by simpa using hα) hF
  have hp : ht.symm.HasPrimitiveVectorWith v (m : ℂ) :=
    ⟨hv, by rw [neg_lie, hT, hHv, hm, neg_smul, neg_neg], hNv ⟨F, hneg⟩⟩
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' ⟨E, hE⟩ (by simpa using ht.e_ne_zero)).mp
    (IsKilling.finrank_rootSpace_eq_one _ ha) ⟨X, hX⟩
  have he : X = c • E := (congrArg Subtype.val hc).symm
  rw [he, map_smul, smul_pow, LinearMap.smul_apply,
    hp.pow_toEnd_f_eq_zero_of_eq_nat rfl, smul_zero]

end ClassicalFPP.SectionFive
