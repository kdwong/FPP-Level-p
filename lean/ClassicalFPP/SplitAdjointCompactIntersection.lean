import ClassicalFPP.SplitAdjointParabolic
import Mathlib.Order.CompactlyGenerated.Basic

/-! The compact intersection of the nonnegative adjoint algebra. -/

noncomputable section
open LieAlgebra

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

/-- A fixed vector belongs to the nonnegative adjoint algebra exactly
when it commutes with the grading element negated by the involution. -/
theorem nonnegativeAdjoint_fixed_iff_commutes
    (θ : g ≃ₗ⁅ℂ⁆ g) (H : g) (hH : θ H = -H) (x : g) (hfix : θ x = x) :
    x ∈ nonnegativeAdjointSubalgebra H ↔ ⁅H, x⁆ = 0 := by
  let A := LieAlgebra.ad ℂ g H
  let U : Submodule ℂ g := ⨆ r : ℝ, ⨆ (_ : 0 < r), A.eigenspace (r : ℂ)
  let V : Submodule ℂ g := ⨆ r : ℝ, ⨆ (_ : r < 0), A.eigenspace (r : ℂ)
  constructor
  · intro hx
    have ha : A x ∈ U := by
      clear hfix
      change x ∈ ⨆ r : {r : ℝ // 0 ≤ r}, A.eigenspace (r.val : ℂ) at hx
      induction hx using Submodule.iSup_induction' with
      | zero => rw [map_zero]; exact U.zero_mem
      | add y z _ _ hy hz => rw [map_add]; exact U.add_mem hy hz
      | mem r y hy =>
        have he : A y = (r.val : ℂ) • y := Module.End.mem_eigenspace_iff.mp hy
        by_cases hr : r.val = 0
        · rw [he, hr, Complex.ofReal_zero, zero_smul]; exact U.zero_mem
        · rw [he]
          exact U.smul_mem _ (Submodule.mem_iSup_of_mem r.val
            (Submodule.mem_iSup_of_mem (lt_of_le_of_ne r.property (Ne.symm hr)) hy))
    have ht : ∀ z ∈ U, θ z ∈ V := by
      intro z hz
      change z ∈ ⨆ r : ℝ, ⨆ (_ : 0 < r), A.eigenspace (r : ℂ) at hz
      induction hz using Submodule.iSup_induction' with
      | zero => rw [map_zero]; exact V.zero_mem
      | add y z _ _ hy hz => rw [map_add]; exact V.add_mem hy hz
      | mem r z hz =>
        by_cases hr : 0 < r
        · have hz' : z ∈ A.eigenspace (r : ℂ) := by simpa only [iSup_pos hr] using hz
          exact Submodule.mem_iSup_of_mem (-r)
            (Submodule.mem_iSup_of_mem (neg_neg_of_pos hr)
              (involution_maps_adjoint_eigenvector θ H hH r z hz'))
        · have hz0 : z = 0 := by simpa only [iSup_neg hr, Submodule.mem_bot] using hz
          rw [hz0, map_zero]; exact V.zero_mem
    have he : θ (A x) = -A x := by
      change θ ⁅H, x⁆ = -⁅H, x⁆
      rw [θ.map_lie, hH, hfix, neg_lie]
    have hb : A x ∈ V := by
      have h := ht (A x) ha
      rw [he] at h
      simpa only [neg_neg] using V.neg_mem h
    have hst : Disjoint {r : ℝ | 0 < r} {r : ℝ | r < 0} := by
      rw [Set.disjoint_left]
      intro r hr hn
      change 0 < r at hr
      change r < 0 at hn
      exact (not_lt_of_gt hr) hn
    have hd : Disjoint U V :=
      (A.eigenspaces_iSupIndep.comp Complex.ofReal_injective).disjoint_biSup_biSup hst
    exact Submodule.disjoint_def.mp hd (A x) ha hb
  · intro hx
    apply Submodule.mem_iSup_of_mem ⟨0, le_refl 0⟩
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅H, x⁆ = (0 : ℂ) • x
    rw [hx, zero_smul]

end ClassicalFPP
