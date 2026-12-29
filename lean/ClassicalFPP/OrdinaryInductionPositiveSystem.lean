import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootTriangularDecomposition
import Mathlib.Algebra.Lie.Weights.Killing
import Mathlib.Data.Finset.DenselyOrdered

/-! Positive systems refining the ordinary parabolic grading. -/

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ClassicalFPP.PositiveCartan

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]

/-- A positive perturbation of the grading preserves strict root signs
and resolves its zero roots according to the second Cartan element. -/
theorem exists_refining_positiveElement (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]
    (Y Z : h) (hZ : ∀ α : h.root, (α.1 Y).re = 0 → (α.1 Z).re ≠ 0) :
    ∃ e : ℝ, 0 < e ∧
      (∀ α : h.root, (α.1 (Y + (e : ℂ) • Z)).re ≠ 0) ∧
      ∀ α : h.root, 0 < (α.1 (Y + (e : ℂ) • Z)).re ↔
        0 < (α.1 Y).re ∨ (α.1 Y).re = 0 ∧ 0 < (α.1 Z).re := by
  classical
  let x (α : h.root) := (α.1 Y).re
  let y (α : h.root) := (α.1 Z).re
  let b (α : h.root) := if x α = 0 then 1 else |x α| / (|y α| + 1)
  have hb (α : h.root) : 0 < b α := by
    by_cases ha : x α = 0
    · simp [b, ha]
    · simpa only [b, if_neg ha] using div_pos (abs_pos.mpr ha) (by positivity : 0 < |y α| + 1)
  obtain ⟨e, he₀, he₁⟩ := Finset.exists_between' ({0} : Finset ℝ) (Finset.univ.image b) (by
    intro a ha c hc
    obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp hc
    have h : a = 0 := Finset.mem_singleton.mp ha
    simpa only [h] using hb α)
  have he : 0 < e := he₀ 0 (Finset.mem_singleton.mpr rfl)
  have hadd (α : h.root) : (α.1 (Y + (e : ℂ) • Z)).re = x α + e * y α := by
    change ((α.1 : Module.Dual ℂ h) (Y + (e : ℂ) • Z)).re = _
    simp only [x, y, map_add, map_smul, Complex.add_re, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rfl
  suffices hsign : ∀ α : h.root, x α + e * y α ≠ 0 ∧
      (0 < x α + e * y α ↔ 0 < x α ∨ x α = 0 ∧ 0 < y α) by
    refine ⟨e, he, fun α ↦ ?_, fun α ↦ ?_⟩
    · rw [hadd]; exact (hsign α).1
    · rw [hadd]; exact (hsign α).2
  intro α
  by_cases ha : x α = 0
  · have hn : y α ≠ 0 := hZ α ha
    rw [ha, zero_add]
    simp [ne_of_gt he, hn, mul_pos_iff_of_pos_left he]
  · have ht := he₁ (b α) (Finset.mem_image.mpr ⟨α, Finset.mem_univ _, rfl⟩)
    rw [show b α = |x α| / (|y α| + 1) by simp [b, ha], lt_div_iff₀ (by positivity)] at ht
    have habs : |e * y α| < |x α| := by rw [abs_mul, abs_of_pos he]; linarith
    obtain ⟨hl, hu⟩ := abs_lt.mp habs
    by_cases hp : 0 < x α
    · rw [abs_of_pos hp] at hl
      have hpos : 0 < x α + e * y α := by linarith
      exact ⟨ne_of_gt hpos, by simp [hpos, hp]⟩
    · have hn : x α < 0 := lt_of_le_of_ne (le_of_not_gt hp) ha
      rw [abs_of_neg hn] at hu
      have hneg : x α + e * y α < 0 := by linarith
      exact ⟨ne_of_lt hneg, by simp [not_lt_of_ge hneg.le, hp, ha]⟩

omit [IsKilling ℂ g] in
/-- When the signs are determined lexicographically by two Cartan elements,
the positive root algebra contains the strict positive part of the first
grading and lies in its nonnegative part. -/
theorem refining_positiveRoot_inclusions
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (Y Z H : h)
    (hs : ∀ α : h.root, 0 < (α.1 H).re ↔
      0 < (α.1 Y).re ∨ (α.1 Y).re = 0 ∧ 0 < (α.1 Z).re) :
    positiveRootSubalgebra h Y ≤ positiveRootSubalgebra h H ∧
      positiveRootSubalgebra h H ≤ nonnegativeRootSubalgebra h Y := by
  classical
  constructor
  · change (positiveRootSubalgebra h Y).toSubmodule ≤ (positiveRootSubalgebra h H).toSubmodule
    simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
    refine iSup₂_le fun χ hχ ↦ ?_
    by_cases hspace : rootSpace h (χ : h → ℂ) = ⊥
    · simp [hspace]
    have hχne : χ ≠ 0 := fun he ↦ by simp [he] at hχ
    let w : Weight ℂ h g := ⟨χ, hspace⟩
    have hn : w.IsNonZero := fun he ↦ hχne (DFunLike.coe_injective he)
    let α : h.root := ⟨w, by simpa [LieSubalgebra.root] using hn⟩
    have hp : 0 < (χ H).re := (hs α).mpr (Or.inl hχ)
    exact le_iSup_of_le χ (le_iSup_of_le hp le_rfl)
  · change (positiveRootSubalgebra h H).toSubmodule ≤ (nonnegativeRootSubalgebra h Y).toSubmodule
    simp only [positiveRootSubalgebra, nonnegativeRootSubalgebra, LieSubmodule.iSup_toSubmodule]
    refine iSup₂_le fun χ hχ ↦ ?_
    by_cases hspace : rootSpace h (χ : h → ℂ) = ⊥
    · simp [hspace]
    have hχne : χ ≠ 0 := fun he ↦ by simp [he] at hχ
    let w : Weight ℂ h g := ⟨χ, hspace⟩
    have hn : w.IsNonZero := fun he ↦ hχne (DFunLike.coe_injective he)
    let α : h.root := ⟨w, by simpa [LieSubalgebra.root] using hn⟩
    have hp : 0 ≤ (χ Y).re := ((hs α).mp hχ).elim le_of_lt (fun ha ↦ ha.1.ge)
    exact le_iSup_of_le χ (le_iSup_of_le hp le_rfl)

end ClassicalFPP.PositiveCartan
