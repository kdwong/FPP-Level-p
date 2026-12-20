import ClassicalFPP.InfinitesimalCharacter
import Mathlib.Order.SupIndep

/-! A positive root algebra determines the signs of all roots. -/

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups

namespace ClassicalFPP

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [IsKilling ℂ g]

set_option maxHeartbeats 1000000 in
theorem rootSpace_le_positiveRootSubalgebra_iff
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H : h) (α : h.root) :
    (rootSpace h (α.1 : h → ℂ)).toSubmodule ≤
      (positiveRootSubalgebra h H).toSubmodule ↔ 0 < (α.1 H).re := by
  classical
  constructor
  · intro hle
    by_contra hn
    let weights : Set (h → ℂ) := {χ | 0 < (χ H).re}
    let W := fun χ : h → ℂ ↦ (rootSpace h χ).toSubmodule
    have hind : iSupIndep W := by
      rw [LieSubmodule.iSupIndep_toSubmodule]
      exact LieModule.iSupIndep_genWeightSpace ℂ h g
    have hα : (α.1 : h → ℂ) ∉ weights := by
      exact hn
    have hdis : Disjoint (W (α.1 : h → ℂ)) (⨆ χ ∈ weights, W χ) :=
      hind.disjoint_biSup hα
    have hsum : (positiveRootSubalgebra h H).toSubmodule ≤
        ⨆ χ ∈ weights, W χ := by
      simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
      refine iSup_le fun χ ↦ iSup_le fun hχ ↦ ?_
      have hw : (χ : h → ℂ) ∈ weights := hχ
      exact le_iSup_of_le (χ : h → ℂ) (le_iSup_of_le hw le_rfl)
    have hzero : (rootSpace h (α.1 : h → ℂ)).toSubmodule = ⊥ :=
      disjoint_self.mp (hdis.mono_right (hle.trans hsum))
    obtain ⟨X, hX, hXne⟩ := α.1.exists_ne_zero
    have hxzero : X = 0 := by
      have hx := hX
      change X ∈ (rootSpace h (α.1 : h → ℂ)).toSubmodule at hx
      rw [hzero, Submodule.mem_bot] at hx
      exact hx
    exact hXne hxzero
  · intro hα
    simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
    exact (le_iSup_of_le α.1 (le_iSup_of_le hα le_rfl))

theorem positiveRootSubalgebra_root_signs_of_eq
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H J : h) :
    positiveRootSubalgebra h H = positiveRootSubalgebra h J →
      ∀ α : h.root, (0 < (α.1 H).re ↔ 0 < (α.1 J).re) := by
  intro he α
  rw [← rootSpace_le_positiveRootSubalgebra_iff h H α,
    ← rootSpace_le_positiveRootSubalgebra_iff h J α, he]

/-- The positive-root Lie algebra is determined by the signs of the
nonzero roots. -/
theorem positiveRootSubalgebra_eq_iff_root_signs
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H J : h) :
    positiveRootSubalgebra h H = positiveRootSubalgebra h J ↔
      ∀ α : h.root, (0 < (α.1 H).re ↔ 0 < (α.1 J).re) := by
  classical
  constructor
  · exact positiveRootSubalgebra_root_signs_of_eq h H J
  · intro hs
    apply LieSubalgebra.toSubmodule_injective
    apply le_antisymm
    · simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
      refine iSup_le fun χ ↦ iSup_le fun hχ ↦ ?_
      by_cases hspace : rootSpace h (χ : h → ℂ) = ⊥
      · simp [hspace]
      have hχ0 : χ ≠ 0 := by
        intro he
        simp [he] at hχ
      let w : Weight ℂ h g := ⟨χ, hspace⟩
      have hw : w.IsNonZero := fun he ↦ hχ0 (DFunLike.coe_injective he)
      let α : h.root := ⟨w, by simpa [LieSubalgebra.root] using hw⟩
      have hα : 0 < (α.1 J).re := (hs α).mp hχ
      exact le_iSup_of_le χ (le_iSup_of_le hα le_rfl)
    · simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
      refine iSup_le fun χ ↦ iSup_le fun hχ ↦ ?_
      by_cases hspace : rootSpace h (χ : h → ℂ) = ⊥
      · simp [hspace]
      have hχ0 : χ ≠ 0 := by
        intro he
        simp [he] at hχ
      let w : Weight ℂ h g := ⟨χ, hspace⟩
      have hw : w.IsNonZero := fun he ↦ hχ0 (DFunLike.coe_injective he)
      let α : h.root := ⟨w, by simpa [LieSubalgebra.root] using hw⟩
      have hα : 0 < (α.1 H).re := (hs α).mpr hχ
      exact le_iSup_of_le χ (le_iSup_of_le hα le_rfl)

end ClassicalFPP
