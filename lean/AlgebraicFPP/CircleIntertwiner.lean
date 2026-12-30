import SharedGK.Modules.Basic
import AlgebraicFPP.ProjectedContinuation
import ClassicalFPP.SectionThreeCircle
import ClassicalFPP.SectionThreeRankOneAction

noncomputable section

open CategoryTheory Langlands.RealCoveringGroups Langlands.HarishChandra Set Filter
open scoped Topology
set_option autoImplicit false

namespace ClassicalFPP.SectionThree

variable {K g : Type} [Group K] [LieRing g] [LieAlgebra ℂ g]
    {P : HarishChandraPair K g} {X Y : GK.{0} P}

/-- Remark 3.8. The identity before division also holds at the zeros
of either raising coefficient. -/
theorem raising_recurrence (A : X ⟶ Y) (E : g) (u : ℂ) (j : ℤ)
    (v v' : X.V) (w w' : Y.V) (hw : w' ≠ 0)
    (hv : X.lieAction E v = ((u + (j : ℂ) + 1) / 2) • v')
    (ht : Y.lieAction E w = ((-u + (j : ℂ) + 1) / 2) • w')
    (c d : ℂ) (hc : GK.linear A v = c • w) (hd : GK.linear A v' = d • w') :
    d * ((j : ℂ) + 1 + u) = c * ((j : ℂ) + 1 - u) := by
  have h := GK.lie A E v
  rw [hv, map_smul, hc, hd, map_smul, ht, smul_smul, smul_smul] at h
  have he : ((u + (j : ℂ) + 1) / 2) * d = c * ((-u + (j : ℂ) + 1) / 2) :=
    smul_left_injective ℂ hw h
  linear_combination 2 * he

/-- The ratio of the coefficients in successive rotation weights. -/
theorem circle_intertwiner_ratio (u c d : ℂ) (j : ℤ) (hc : c ≠ 0)
    (hr : (j : ℂ) + 1 + u ≠ 0)
    (he : d * ((j : ℂ) + 1 + u) = c * ((j : ℂ) + 1 - u)) :
    d / c = ((j : ℂ) + 1 - u) / ((j : ℂ) + 1 + u) := by
  rw [div_eq_div_iff hc hr, he, mul_comm c]

/-- Equal parities give the transition from weight zero to weight two. -/
theorem circle_equal_parity (u c d : ℂ) (hc : c ≠ 0) (hr : 1 + u ≠ 0)
    (he : d * (1 + u) = c * (1 - u)) :
    d / c = (1 - u) / (1 + u) := by
  rw [div_eq_div_iff hc hr, he, mul_comm c]

/-- For opposite parities the weights are −1 and 1. The quotient is −1
also at the removable singularity, whenever the quotient is regular there. -/
theorem circle_opposite_parity (E : Finset ℂ) (a : ℂ → ℂ) (ha : MeromorphicOn a univ)
    (he : ∀ s : ℝ, 0 < s → (s : ℂ) ∉ E → a s * (s : ℂ) = -(s : ℂ))
    (z : ℂ) (hz : ContinuousAt a z) : a z = -1 := by
  have h := meromorphic_of_regular_ray E ha (MeromorphicOn.const (-1 : ℂ))
    (fun s hs hE ↦ mul_right_cancel₀ (show (s : ℂ) ≠ 0 by exact_mod_cast hs.ne')
      ((he s hs hE).trans (neg_one_mul (s : ℂ)).symm))
  exact tendsto_nhds_unique_of_eventuallyEq
    (hz.tendsto.mono_left nhdsWithin_le_nhds) tendsto_const_nhds (h z)

end ClassicalFPP.SectionThree
