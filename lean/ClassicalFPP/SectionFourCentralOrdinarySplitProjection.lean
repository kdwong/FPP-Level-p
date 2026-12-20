import ClassicalFPP.SectionFourCentralOrdinaryTraceVanishing
import ClassicalFPP.SectionFourCentralOriginalSplitProjection
import ClassicalFPP.SectionFourCentralCartanDecomposition

/-! The Killing-orthogonal split projection annihilates the actual compact tangent. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
local notation "Q" => centralOriginalOrdinaryParabolicPair s hs hpos μ hμ hlen hform
local notation "S" => centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp

private local instance : IsKilling ℂ g := isKilling_complexification

private local instance : (G).cartan.IsCartanSubalgebra := (G).isCartan

/-- The Killing-orthogonal split projection has kernel equal to the
Killing annihilator of the split Cartan subspace. -/
theorem centralOriginalSplitProjection_eq_zero_of_killing
    (x : g)
    (hzero : ∀ Y : (G).splitSpace,
      killingForm ℂ g x ((G).splitInclusion Y) = 0) :
    centralOriginalSplitProjection s hs hpos μ hμ hlen hform x = 0 := by
  let F := centralOriginalSplitProjection s hs hpos μ hμ hlen hform
  let Z : (G).splitSpace := F x
  have hsplit (Y : (G).splitSpace) :
      killingForm ℂ g Z.val.val Y.val.val = 0 := by
    have hp := centralOriginalSplitProjection_orthogonal
      s hs hpos μ hμ hlen hform x Y
    exact hp.symm.trans (hzero Y)
  have hall (H : (G).cartan) :
      killingForm ℂ g Z.val.val H.val = 0 := by
    let K : (G).cartan := (1 / 2 : ℂ) • (H + (G).thetaCartan H)
    have hd : H = (G).splitPart H + K := by
      rw [(G).splitPart_apply]
      dsimp only [K]
      module
    have hs : killingForm ℂ g Z.val.val ((G).splitPart H).val.val = 0 :=
      hsplit ((G).splitPart H)
    have hk : killingForm ℂ g Z.val.val K.val = 0 := by
      rw [LieModule.traceForm_comm ℂ g g]
      exact (G).compactPart_orthogonal_split H Z
    rw [hd]
    change killingForm ℂ g Z.val.val ((G).cartan.incl ((G).splitPart H + K)) = 0
    rw [map_add, map_add]
    change killingForm ℂ g Z.val.val ((G).splitPart H).val.val +
      killingForm ℂ g Z.val.val K.val = 0
    rw [hs, hk, zero_add]
  have hz : (Z.val : (G).cartan) = 0 :=
    (IsKilling.traceForm_cartan_nondegenerate ℂ g (G).cartan).1 Z.val
      (fun H ↦ hall H)
  apply Subtype.ext
  change Z.val = 0
  exact hz

/-- The actual Killing-orthogonal split projection is zero on every
compact tangent of the full central ordinary stabilizer. -/
theorem centralOriginalSplitProjection_compact_zero
    (D : AlgebraicGroupLieAlgebra ℂ
      (ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs)) :
    centralOriginalSplitProjection s hs hpos μ hμ hlen hform
      ((Q).inclusion D : g) = 0 := by
  apply centralOriginalSplitProjection_eq_zero_of_killing
    s hs hpos μ hμ hlen hform
  intro Y
  let P := originalSymplecticCartanPair n
  have hθY : complexificationLieEquiv P.theta Y.val.val = -Y.val.val := by
    have hY := Module.End.mem_eigenspace_iff.mp Y.property
    change (G).thetaCartan Y.val = (-1 : ℂ) • Y.val at hY
    rw [← (G).theta_include, hY]
    simp
  have hspan : Y.val.val ∈ centralComplexSplitSpan s hs :=
    centralCommonCartan_theta_neg_mem_splitSpan s hs Y.val hθY
  exact centralOriginalOrdinaryCompact_tangent_killing_split
    s hs D ⟨Y.val.val, hspan⟩

/-- The actual split projection restricted to the central ordinary parabolic. -/
def centralOriginalOrdinarySplitProjection : (S) →ₗ[ℂ] (G).splitSpace :=
  (centralOriginalSplitProjection s hs hpos μ hμ hlen hform).comp (S).incl.toLinearMap

theorem centralOriginalOrdinarySplitProjection_compact_zero
    (D : AlgebraicGroupLieAlgebra ℂ
      (ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs)) :
    centralOriginalOrdinarySplitProjection s hs hpos μ hμ hlen hform ((Q).inclusion D) = 0 :=
  centralOriginalSplitProjection_compact_zero s hs hpos μ hμ hlen hform D

/-- Every split Cartan direction is attained by the restricted projection. -/
theorem centralOriginalOrdinarySplitProjection_surjective :
    Function.Surjective
      (centralOriginalOrdinarySplitProjection s hs hpos μ hμ hlen hform) := by
  intro Y
  let H : (G).cartan := Y.val
  have hL : H.val ∈ (G).levi := (G).cartan_le_ordinaryLevi H.property
  have hS : H.val ∈ S :=
    (centralOriginalOrdinaryLevi_le_parabolic s hs hpos μ hμ hlen hform) hL
  refine ⟨⟨H.val, hS⟩, ?_⟩
  apply Subtype.ext
  change ((centralOriginalSplitProjection s hs hpos μ hμ hlen hform H.val :
    (G).splitSpace) : (G).cartan) = H
  rw [centralOriginalSplitProjection_cartan]
  have hY := Module.End.mem_eigenspace_iff.mp Y.property
  change (G).thetaCartan H = (-1 : ℂ) • H at hY
  rw [hY]
  module

end ClassicalFPP.SectionFour
