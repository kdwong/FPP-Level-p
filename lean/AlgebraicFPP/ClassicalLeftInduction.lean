import SharedGK.Modules.Basic
import AlgebraicFPP.ClassicalGoodRange
import AlgebraicFPP.LeftGoodRange

noncomputable section
open LieAlgebra Matrix Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 680000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The irreducibility assertion of [KV95, Thm. 0.50] in the
strictly good range, with the left normalization of the paper. -/
def LeftGoodRangeTheorem : Prop :=
  ∀ {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
    [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
    {A : Type} [CommRing A] [HopfAlgebra ℝ A] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
    (P : CartanPair A g) (K : CompactRealization A), P.AdjointDefinedOverReal →
    (∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1) →
    LeftGoodRangeIrreducibility (P := P) K.linearlyReductive

theorem LeftGoodRangeTheorem.right (h : LeftGoodRangeTheorem) :
    ClassicalGoodRange := by
  intro g _ _ _ _ _ A _ _ _ P K hr hk
  exact goodRangeSimple_of_left K.linearlyReductive (h P K hr hk)

end ClassicalFPP.ABPTV
