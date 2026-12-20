import ClassicalFPP.SectionFourCentralOrdinaryTangentSupport
import ClassicalFPP.SectionFourCentralComplexSplitCentralizer
import ClassicalFPP.CartanCompactKillingForm

/-! Killing orthogonality of the actual central compact tangent and real split subspace. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp

/-- The compact tangent of the full split-element stabilizer lies in the
compact summand of the original Cartan decomposition. -/
theorem centralOriginalOrdinaryCompact_tangent_mem_k
    (D : AlgebraicGroupLieAlgebra ℂ
      (ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs)) :
    (centralOriginalOrdinaryAmbientPair s hs).inclusion D ∈
      (originalSymplecticCartanPair n).k := by
  let P := originalSymplecticCartanPair n
  change P.inclusion
    (coordinateTangentMap (centralOriginalOrdinaryComplexRestriction s hs) D) ∈ P.k
  change P.inclusion
    (coordinateTangentMap (centralOriginalOrdinaryComplexRestriction s hs) D) ∈
      complexifiedLieSubalgebra (fixedLieSubalgebra P.theta)
  rw [← P.range_eq_fixed]
  exact ⟨_, rfl⟩

/-- The Killing form vanishes between the full compact stabilizer tangent
and every split direction of the central Levi. -/
theorem centralOriginalOrdinaryCompact_tangent_killing_split
    (D : AlgebraicGroupLieAlgebra ℂ
      (ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs))
    (H : centralComplexSplitSpan s hs) :
    killingForm ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ)
      ((centralOriginalOrdinaryAmbientPair s hs).inclusion D) H.val = 0 := by
  let P := originalSymplecticCartanPair n
  let x : P.k := ⟨(centralOriginalOrdinaryAmbientPair s hs).inclusion D,
    centralOriginalOrdinaryCompact_tangent_mem_k s hs D⟩
  have htheta : complexificationLieEquiv P.theta H.val = -H.val := by
    exact centralComplexSplitSpan_theta_neg s hs H
  let y : P.p := ⟨H.val,
    (cartan_noncompact_iff_theta_neg (P := P) H.val).mpr htheta⟩
  exact P.compact_noncompact_killingForm x y

end ClassicalFPP.SectionFour
