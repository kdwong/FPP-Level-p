import ClassicalFPP.ParabolicLeviReductive
import ClassicalFPP.ParabolicDeterminantTwist

/-! The nilradicals of nested parabolics in the same positive system. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 2500

namespace ClassicalFPP.ProperThetaStableParabolic
section Lie

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]

private theorem positive_le_of_centralizer_le
    (C D : PositiveCartan g) (h : C = D) (v : C.h) (w : D.h)
    (hv : ∀ α : C.h.root, C.rootBase.IsPos α → 0 ≤ (α.val v).re)
    (hw : ∀ α : D.h.root, D.rootBase.IsPos α → 0 ≤ (α.val w).re)
    (hr : ∀ α : C.h.root, (α.val v).im = 0)
    (hc : ∀ x : g, ⁅v.val,x⁆ = 0 → ⁅w.val,x⁆ = 0) :
    positiveRootSubalgebra D.h w ≤ positiveRootSubalgebra C.h v := by
  subst D
  let _ := C.rootSystem.indexNeg
  have hpos (α : C.h.root) (hα : 0 < (α.val w).re) : 0 < (α.val v).re := by
    have hp : C.rootBase.IsPos α := by
      by_contra hn
      have ht := hw (-α) ((RootPairing.Base.IsPos.neg_iff_not C.rootBase α).mpr hn)
      change 0 ≤ (C.rootSystem.root (-α) w).re at ht
      rw [show C.rootSystem.root (-α) = -C.rootSystem.root α from
        C.rootSystem.root_eq_neg_iff.mpr rfl, LinearMap.neg_apply, Complex.neg_re, neg_nonneg] at ht
      exact hα.not_ge ht
    refine (hv α hp).lt_of_ne ?_
    intro hz
    have h0 : α.val v = 0 := Complex.ext hz.symm (hr α)
    obtain ⟨x,hx,hne⟩ := α.val.exists_ne_zero
    have he : ⁅v.val,x⁆ = α.val v • x := IsKilling.lie_eq_smul_of_mem_rootSpace hx v
    rw [h0,zero_smul] at he
    have hw' : ⁅w.val,x⁆ = α.val w • x := IsKilling.lie_eq_smul_of_mem_rootSpace hx w
    have hn := (smul_eq_zero.mp (hw'.symm.trans (hc x he))).resolve_right hne
    rw [hn,Complex.zero_re] at hα
    exact lt_irrefl 0 hα
  change (positiveRootSubalgebra C.h w).toSubmodule ≤
    (positiveRootSubalgebra C.h v).toSubmodule
  simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun χ ↦ iSup_le fun hχ ↦ ?_
  by_cases hb : rootSpace C.h (χ : C.h → ℂ) = ⊥
  · simp only [hb,LieSubmodule.bot_toSubmodule,bot_le]
  let a : Weight ℂ C.h g := ⟨χ,hb⟩
  have ha : a.IsNonZero := by
    intro h
    have hz : χ = 0 := DFunLike.coe_injective h
    simp [hz] at hχ
  let α : C.h.root := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
  exact le_iSup_of_le χ (le_iSup_of_le (hpos α hχ) le_rfl)

end Lie

universe u
variable {A₀ B₁ B₂ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P : CartanPair A₀ g₀} (Q₁ : ProperThetaStableParabolic P B₁)
  (Q₂ : ProperThetaStableParabolic P B₂)

local notation "𝔤" => ℂ ⊗[ℝ] g₀

/-- Inclusion of the Levi subalgebras reverses inclusion of their
nilradicals when the two gradings are in the same closed chamber. -/
theorem nested_radical_le (h : Q₁.C = Q₂.C) (hl : Q₁.l ≤ Q₂.l) : Q₂.u ≤ Q₁.u := by
  apply positive_le_of_centralizer_le Q₁.C Q₂.C h Q₁.grading Q₂.grading
    Q₁.adapted Q₂.adapted Q₁.grading_real
  exact fun x hx ↦ Q₂.mem_levi_iff_grading_lie_eq_zero.mp
    (hl (Q₁.mem_levi_iff_grading_lie_eq_zero.mpr hx))

/-- The fine nilradical is the sum of the outer nilradical and the
nilradical inside the outer Levi. -/
theorem nested_radical_split (h : Q₁.C = Q₂.C) (hl : Q₁.l ≤ Q₂.l) (hq : Q₁.q ≤ Q₂.q) :
    Q₁.u.toSubmodule = Q₂.u.toSubmodule ⊔ (Q₁.u.toSubmodule ⊓ Q₂.l.toSubmodule) := by
  have hu := Q₁.nested_radical_le Q₂ h hl
  have hu' : Q₂.u.toSubmodule ≤ Q₁.u.toSubmodule := hu
  apply le_antisymm ?_ (sup_le hu' inf_le_left)
  intro x hx
  let y : Q₂.q := ⟨x,hq (Q₁.radical_le_parabolic hx)⟩
  let z := Q₂.projection y
  let zq := LieSubalgebra.inclusion Q₂.levi_le_parabolic z
  have hz : Q₂.projection (y - zq) = 0 := by
    change Q₂.projection (y - LieSubalgebra.inclusion Q₂.levi_le_parabolic z) = 0
    rw [map_sub,Q₂.projection_levis,sub_self]
  have hxu : x - (z : 𝔤) ∈ Q₂.u := (Q₂.projection_kernel (y - zq)).mp hz
  have hz' : (z : 𝔤) ∈ Q₁.u := by
    rw [← sub_sub_cancel x (z : 𝔤)]
    exact Q₁.u.sub_mem hx (hu hxu)
  exact Submodule.mem_sup.mpr
    ⟨x - (z : 𝔤),hxu,(z : 𝔤),⟨hz',z.property⟩,sub_add_cancel _ _⟩

end ClassicalFPP.ProperThetaStableParabolic
