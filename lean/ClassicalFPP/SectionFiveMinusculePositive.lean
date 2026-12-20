import ClassicalFPP.SectionFiveMinusculeBase
import LanglandsLean.AlgebraicGroups.RootData.SplitCartanLieBasis
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootTriangularDecomposition
import Mathlib.Data.Fin.SuccPredOrder

/-! Identification of the concrete positive algebra with the positive root sum. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

private theorem positive_rootSpace_le_of_simple_mem
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [IsKilling ℂ g]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (b : (IsKilling.rootSystem h).Base)
    (S : LieSubalgebra ℂ g) (v : b.support → g)
    (hv : ∀ i, v i ∈ rootSpace h (i.val.val : h → ℂ)) (hne : ∀ i, v i ≠ 0)
    (hS : ∀ i, v i ∈ S) {α : h.root} (hα : b.IsPos α) :
    (rootSpace h α.val).toSubmodule ≤ S.toSubmodule := by
  have hex (i : b.support) : ∃ e f : g,
      IsSl2Triple ((IsKilling.rootSystem h).coroot i : g) e f ∧
      e ∈ rootSpace h (i.val.val : h → ℂ) ∧ f ∈ rootSpace h (-i.val.val : LieModule.Weight ℂ h g) := by
    obtain ⟨H, e, f, ht, he, hf⟩ :=
      IsKilling.exists_isSl2Triple_of_weight_isNonZero (h.isNonZero_coe_root i.val)
    exact ⟨e, f, ht.h_eq_coroot (h.isNonZero_coe_root i.val) he hf ▸ ht, he, hf⟩
  choose e f ht he hf using hex
  apply Langlands.RootData.positive_rootSpace_le_of_simpleRootVectors_mem b S e f ht he hf ?_ hα
  intro i
  let u : rootSpace h (i.val.val : h → ℂ) := ⟨v i, hv i⟩
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' u
    (fun hz ↦ hne i (congrArg Subtype.val hz))).mp
      (IsKilling.finrank_rootSpace_eq_one _ (h.isNonZero_coe_root i.val)) ⟨e i, he i⟩
  have hce : c • v i = e i := congrArg Subtype.val hc
  exact hce ▸ S.smul_mem c (hS i)

variable (n : ℕ)
local notation "𝔤" => LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ
local notation "𝔥" => minusculeCartan (I := Fin (n + 1))

def minusculeIndexedRoot : Fin (n + 1) → 𝔤 :=
  Fin.lastCases (minusculeLongRoot (Fin.last n))
    (fun i ↦ minusculeDifferenceRoot i.castSucc i.succ)

theorem minusculeIndexedRoot_mem (i : Fin (n + 1)) :
    minusculeIndexedRoot n i ∈ minusculePositiveAlgebra n := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · exact LieSubalgebra.subset_lieSpan ⟨Sum.inr (), by
      simp [minusculeSimpleSymplecticRoot, minusculeIndexedRoot]⟩
  · exact LieSubalgebra.subset_lieSpan ⟨Sum.inl j, by
      simp [minusculeSimpleSymplecticRoot, minusculeIndexedRoot]⟩

theorem minusculeIndexedRoot_ne_zero (i : Fin (n + 1)) : minusculeIndexedRoot n i ≠ 0 := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · intro hz
    have h := congrArg (fun X : 𝔤 ↦ X.val (.inl (Fin.last n)) (.inr (Fin.last n))) hz
    simp [minusculeIndexedRoot, minusculeLongRoot, SectionFour.symplecticUpper,
      SectionFour.symmetricRoot] at h
  · intro hz
    have h := congrArg (fun X : 𝔤 ↦ X.val (.inl j.castSucc) (.inl j.succ)) hz
    simp [minusculeIndexedRoot, minusculeDifferenceRoot, SectionFour.symplecticLevi,
      SectionFour.symplecticLeviMatrix] at h

theorem minusculeIndexedRoot_weight (i : Fin (n + 1)) :
    minusculeIndexedRoot n i ∈ rootSpace 𝔥 (minusculeSimpleWeight i : 𝔥 → ℂ) := by
  apply weightSpace_le_genWeightSpace 𝔤 _
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa [minusculeIndexedRoot, minusculeSimpleWeight] using minusculeLongRoot_weight (Fin.last n)
  · have hj : j.val + 1 < n + 1 := Nat.add_lt_add_right j.isLt 1
    simpa [minusculeIndexedRoot, minusculeSimpleWeight, hj] using
      minusculeDifferenceRoot_weight j.castSucc j.succ

set_option maxHeartbeats 800000 in
theorem exists_minusculePositiveAlgebra :
    ∃ (b : (IsKilling.rootSystem 𝔥).Base) (s : b.support ≃ Fin (n + 1)) (H : 𝔥),
      (∀ i : b.support, (IsKilling.rootSystem 𝔥).root i = minusculeSimpleWeight (s i)) ∧
      (∀ α : (𝔥).root, b.IsPos α ↔ 0 < (α.1 H).re) ∧
      (∀ α : (𝔥).root, (α.1 H).re ≠ 0) ∧
      minusculePositiveAlgebra n = positiveRootSubalgebra 𝔥 H := by
  classical
  obtain ⟨b, s, _, hcoord⟩ := exists_minusculeBase (r := n + 1)
  let H : 𝔥 := minusculeCartanEquiv.symm (fun i ↦ (n : ℂ) + 1 - (i.val : ℂ))
  have hc (i : Fin (n + 1)) : minusculeCartanCoordinate i H = (n : ℂ) + 1 - (i.val : ℂ) :=
    congrFun (minusculeCartanEquiv.apply_symm_apply _) i
  have hSimple (i : Fin (n + 1)) : 0 < (minusculeSimpleWeight i H).re := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [minusculeSimpleWeight, hc]
    · have hj : j.val + 1 < n + 1 := Nat.add_lt_add_right j.isLt 1
      have he : minusculeSimpleWeight j.castSucc H = 1 := by
        simp only [minusculeSimpleWeight, Fin.val_castSucc, hj, if_true,
          Fin.orderSucc_castSucc, LinearMap.sub_apply, hc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
        ring
      rw [he]
      norm_num
  have hH (i : b.support) : 0 < (i.val.val H).re := by
    change 0 < ((IsKilling.rootSystem 𝔥).root i H).re
    rw [hcoord i]
    exact hSimple (s i)
  have hpos (α : (𝔥).root) (hα : b.IsPos α) : 0 < (α.1 H).re := by
    refine hα.induction_on_add
      (p := fun α : (𝔥).root ↦ 0 < ((IsKilling.rootSystem 𝔥).root α H).re) ?_ ?_
    · exact fun i hi ↦ hH ⟨i, hi⟩
    · intro i j k hk hi hj
      rw [hk, LinearMap.add_apply, Complex.add_re]
      exact add_pos hi (hH ⟨j, hj⟩)
  have hneg (α : (𝔥).root) :
      ¬ b.IsPos α → (α.1 H).re < 0 := by
    intro hα
    have hn := hpos _ ((RootPairing.Base.IsPos.or_neg b α).resolve_left hα)
    change 0 < ((IsKilling.rootSystem 𝔥).root
      ((IsKilling.rootSystem 𝔥).reflectionPerm α α) H).re at hn
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self,
      LinearMap.neg_apply, Complex.neg_re] at hn
    exact neg_pos.mp hn
  have hbase (α : (𝔥).root) : b.IsPos α ↔ 0 < (α.1 H).re :=
    ⟨hpos α, fun ha ↦ Classical.byContradiction fun hn ↦ (hneg α hn).not_gt ha⟩
  have hv (i : b.support) : minusculeIndexedRoot n (s i) ∈ rootSpace 𝔥 (i.val.val : 𝔥 → ℂ) := by
    have hi : (minusculeSimpleWeight (s i) : 𝔥 → ℂ) = i.val.val :=
      funext fun H ↦ (LinearMap.congr_fun (hcoord i) H).symm
    exact hi ▸ minusculeIndexedRoot_weight n (s i)
  have hmem (i : b.support) : minusculeIndexedRoot n (s i) ∈ positiveRootSubalgebra 𝔥 H := by
    apply LieSubmodule.mem_iSup_of_mem (i.val.val : Module.Dual ℂ 𝔥)
    exact LieSubmodule.mem_iSup_of_mem (hH i) (hv i)
  refine ⟨b, s, H, hcoord, hbase, ?_, le_antisymm ?_ ?_⟩
  · intro α
    by_cases hα : b.IsPos α
    · exact (hpos α hα).ne'
    · exact (hneg α hα).ne
  · rw [minusculePositiveAlgebra, LieSubalgebra.lieSpan_le]
    rintro _ ⟨a, rfl⟩
    cases a with
    | inl j => simpa [minusculeIndexedRoot, minusculeSimpleSymplecticRoot] using hmem (s.symm j.castSucc)
    | inr j => simpa [minusculeIndexedRoot, minusculeSimpleSymplecticRoot] using hmem (s.symm (Fin.last n))
  · change (⨆ a : Module.Dual ℂ 𝔥, ⨆ (_ : 0 < (a H).re),
        rootSpace 𝔥 (a : 𝔥 → ℂ)).toSubmodule ≤ (minusculePositiveAlgebra n).toSubmodule
    simp only [LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun a ↦ iSup_le fun ha ↦ ?_
    by_cases hz : rootSpace 𝔥 (a : 𝔥 → ℂ) = ⊥
    · simp [hz]
    · let w : LieModule.Weight ℂ 𝔥 𝔤 := ⟨a, hz⟩
      have hw : w.IsNonZero := by
        intro hw
        have hzero : a = 0 := DFunLike.coe_injective hw
        simp [hzero] at ha
      let α : (𝔥).root := ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
      exact positive_rootSpace_le_of_simple_mem (g := 𝔤) 𝔥 b (minusculePositiveAlgebra n)
        (fun i ↦ minusculeIndexedRoot n (s i)) hv
        (fun i ↦ minusculeIndexedRoot_ne_zero n (s i))
        (fun i ↦ minusculeIndexedRoot_mem n (s i)) (α := α) ((hbase α).mpr ha)

end ClassicalFPP.SectionFive
