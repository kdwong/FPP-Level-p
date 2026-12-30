import ClassicalFPP.NestedParabolicDeterminants
import ClassicalFPP.OppositeParabolicRoots

/-! The relation between the nilradicals is forced by inclusion
of the parabolics relative to the common Cartan subalgebra. -/

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour.NestedNormalizedParabolicData

universe u


variable {A₀ B₁ B₂ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P : CartanPair A₀ g₀} {Q₁ : ProperThetaStableParabolic P B₁}
  [Q₁.ambientPair.Presentation] {Q₂ : ProperThetaStableParabolic P B₂}
  [Q₂.ambientPair.Presentation] (N : NestedNormalizedParabolicData Q₁ Q₂)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "R" => N.relative

private theorem fineRadical_contains (C : PositiveCartan 𝔤) (hC : C = Q₂.C) (H : C.h)
    (hle : (nonnegativeRootSubalgebra C.h H).toSubmodule ≤ Q₂.q.toSubmodule) :
    Q₂.u ≤ positiveRootSubalgebra C.h H := by
  subst C
  have hpos (α : Q₂.C.h.root) (hα : 0 < (α.1 Q₂.grading).re) : 0 < (α.1 H).re := by
    by_contra! hn
    let β := Q₂.C.rootSystem.reflectionPerm α α
    have hβ : Q₂.C.rootSystem.root β = -Q₂.C.rootSystem.root α :=
      Q₂.C.rootSystem.root_eq_neg_iff.mpr rfl
    have he (x : Q₂.C.h) : β.1 x = -(α.1 x) :=
      congrArg (fun w : Module.Dual ℂ Q₂.C.h ↦ w x) hβ
    have hH : 0 ≤ (β.1 H).re := by rwa [he, Complex.neg_re, neg_nonneg]
    have hy : 0 < ((β.1.toLinear : Module.Dual ℂ Q₂.C.h) (-Q₂.grading)).re := by
      rw [map_neg]
      change 0 < (-(β.1 Q₂.grading)).re
      rwa [he, neg_neg]
    have h₁ : (rootSpace Q₂.C.h (β.1 : Q₂.C.h → ℂ)).toSubmodule ≤ Q₂.q.toSubmodule := by
      apply le_trans _ hle
      simp only [nonnegativeRootSubalgebra, LieSubmodule.iSup_toSubmodule]
      exact le_iSup_of_le β.1.toLinear (le_iSup_of_le hH le_rfl)
    have h₂ : (rootSpace Q₂.C.h (β.1 : Q₂.C.h → ℂ)).toSubmodule ≤ Q₂.oppositeRadical.toSubmodule := by
      simp only [ProperThetaStableParabolic.oppositeRadical, positiveRootSubalgebra,
        LieSubmodule.iSup_toSubmodule]
      exact le_iSup_of_le β.1.toLinear (le_iSup_of_le hy le_rfl)
    have hz := (le_inf h₁ h₂).trans Q₂.isCompl_parabolic_oppositeRadical.disjoint.le_bot
    exact β.1.genWeightSpace_ne_bot' (LieSubmodule.toSubmodule_injective (eq_bot_iff.mpr hz))
  change Q₂.u.toSubmodule ≤ (positiveRootSubalgebra Q₂.C.h H).toSubmodule
  simp only [ProperThetaStableParabolic.u, positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun χ ↦ iSup_le fun hχ ↦ ?_
  by_cases hb : rootSpace Q₂.C.h (χ : Q₂.C.h → ℂ) = ⊥
  · simp only [hb, LieSubmodule.bot_toSubmodule, bot_le]
  · let w : LieModule.Weight ℂ Q₂.C.h 𝔤 := ⟨χ, hb⟩
    have hw : w.IsNonZero := by
      intro hw
      have hz : χ = 0 := DFunLike.coe_injective hw
      simp [hz] at hχ
    let α : Q₂.C.h.root := ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
    exact le_iSup_of_le χ (le_iSup_of_le (hpos α hχ) le_rfl)

include N in
theorem radical_inclusion : Q₂.u ≤ Q₁.u := by
  refine fineRadical_contains Q₁.C N.commonCartan Q₁.grading ?_
  rw [← Q₁.parabolic_eq_nonnegative_submodule]
  exact N.parabolic_le

include N in
theorem radical_decomposition :
    Q₁.u.toSubmodule = Q₂.u.toSubmodule ⊔ (Q₁.u.toSubmodule ⊓ Q₂.l.toSubmodule) := by
  have hu := N.radical_inclusion
  have hu' : Q₂.u.toSubmodule ≤ Q₁.u.toSubmodule := hu
  apply le_antisymm ?_ (sup_le hu' inf_le_left)
  intro x hx
  let y : Q₂.q := ⟨x, N.parabolic_le
    (Q₁.radical_le_parabolic hx)⟩
  let z := Q₂.projection y
  let zq := LieSubalgebra.inclusion Q₂.levi_le_parabolic z
  have hz : Q₂.projection (y - zq) = 0 := by
    change Q₂.projection (y - LieSubalgebra.inclusion Q₂.levi_le_parabolic z) = 0
    rw [map_sub, Q₂.projection_levis, sub_self]
  have hxu : x - (z : 𝔤) ∈ Q₂.u := (Q₂.projection_kernel (y - zq)).mp hz
  have hzR : (z : 𝔤) ∈ Q₁.u := by
    have he : x - (x - (z : 𝔤)) = (z : 𝔤) := by abel
    rw [← he]
    exact Q₁.u.sub_mem hx (hu hxu)
  exact Submodule.mem_sup.mpr
    ⟨x - (z : 𝔤), hxu, (z : 𝔤), ⟨hzR, z.property⟩, sub_add_cancel _ _⟩

end ClassicalFPP.SectionFour.NestedNormalizedParabolicData
