import AlgebraicFPP.Symplectic.Restriction
import ClassicalFPP.RationalFixedAdjointEigenspace

/-! Tangent elements of a stabilizer centralize each fixed vector. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open TauCeti.Comodule

namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A g} {Q : GKCoordinates B (ℂ ⊗[ℝ] g)}
  (r : GKCoordinates.CompactRestriction P.pairCoordinates Q)

include r in
/-- The differential of a rational compact action fixing `H` annihilates `H`. -/
theorem compactRestriction_commutes (H : ℂ ⊗[ℝ] g)
    (h : Q.adjoint.coact H = H ⊗ₜ[ℂ] (1 : B)) (D : AlgebraicGroupLieAlgebra ℂ B) :
    ⁅H, Q.inclusion D⁆ = 0 := by
  have h1 : tangentFunctional B D 1 = 0 := by
    change Coalgebra.counit (R := ℂ) (D.val 1) = 0
    rw [D.val.map_one_eq_zero, map_zero]
  rw [← lie_skew, ← compactRestriction_differential r D H, h,
    LinearMap.tensorComponent_tmul, h1, zero_smul, neg_zero]

end ClassicalFPP.ABPTV
