import ClassicalFPP.SectionFourCentralOrdinarySplitProjectionInvariant
import ClassicalFPP.SectionFourCentralOrdinarySplitData

/-! The split characters of the actual central ordinary parabolic. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
local notation "S" => centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform
local notation "Q" => centralOriginalOrdinaryParabolicPair s hs hpos μ hμ hlen hform
local notation "P" => centralOriginalOrdinaryAmbientPair s hs
local notation "B" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp

private local instance : IsKilling ℂ g := isKilling_complexification

/-- The split projection on the actual ordinary parabolic is invariant under
its full rational compact stabilizer. -/
theorem centralOriginalOrdinarySplitProjection_invariant :
    CentralSplitProjectionInvariant s hs hpos μ hμ hlen hform := by
  intro X
  let π := centralOriginalSplitProjection s hs hpos μ hμ hlen hform
  let i := (S).incl.toLinearMap
  have hnat := LinearMap.congr_fun
    (centralOriginalOrdinaryParabolicPair_adjoint
      s hs hpos μ hμ hlen hform) X
  change (i.rTensor B) ((Q).adjoint.coact X) = (P).adjoint.coact (i X) at hnat
  change (π.comp i).rTensor B ((Q).adjoint.coact X) =
    π (i X) ⊗ₜ[ℂ] (1 : B)
  calc
    _ = π.rTensor B ((i.rTensor B) ((Q).adjoint.coact X)) := by
      rw [← LinearMap.rTensor_comp_apply]
    _ = π.rTensor B ((P).adjoint.coact (i X)) := by rw [hnat]
    _ = π (i X) ⊗ₜ[ℂ] (1 : B) :=
      centralOriginalSplitProjection_adjoint_invariant
        s hs hpos μ hμ hlen hform (i X)

/-- Actual split characters exist for every continuous functional on the
central split Cartan, with the prescribed differential and trivial compact
character. -/
def centralOriginalOrdinarySplitData_actual :
    OrdinaryInduction.SplitData
      (centralOriginalOrdinaryNormalizedData_actual
        s hs hpos μ hμ hlen hform)
      (G).splitSpace :=
  centralOriginalOrdinarySplitData s hs hpos μ hμ hlen hform
    (centralOriginalOrdinarySplitProjection_invariant
      s hs hpos μ hμ hlen hform)

end ClassicalFPP.SectionFour
