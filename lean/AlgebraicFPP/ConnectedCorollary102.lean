import SharedGK.Modules.Basic
import AlgebraicFPP.LeftFiniteProduct
import AlgebraicFPP.CompactOrbitsDescent

noncomputable section
open LieAlgebra WithConv Langlands.RealCoveringGroups
open scoped ComplexConjugate TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule ABPTV

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]

namespace ABPTV

/-- Corollary 10.2 for a nonempty finite product of connected factors.
The realization of the compact group of the product supplies all the
compact conjugacy hypotheses on its quotient. The two positive systems
on the quotient may be chosen independently of the ones on the factors. -/
theorem corollary102_of_connected_factors (F : ProductFactor) (L : List ProductFactor)
    (hc : ∀ M ∈ F :: L, M.ConnectedCompact)
    (h : ∀ M ∈ F :: L, M.D.HasKillingNorm ∧
      LeftFirstLevelAssertion M.K.linearlyReductive M.D M.C)
    [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
    (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A)) :
    let M := ProductFactor.finiteProduct F L
    ∀ (P : CartanPair A M.g) (p : Inflation A M.A),
      p.upstairs P = M.P →
      ∀ D : CompactWeightData P, D.HasKillingNorm →
      ∀ C : PositiveCartan (ℂ ⊗[ℝ] M.g), LeftFirstLevelAssertion ha D C := by
  intro M P p e
  have hr : (p.upstairs P).AdjointDefinedOverReal := by
    rw [e]
    exact M.adjoint
  exact corollary102_left_connected F L hc h ha P p e
    (p.compact_orbits_downstairs P M.K hr)

end ABPTV
end ClassicalFPP
