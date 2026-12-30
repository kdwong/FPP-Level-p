import SharedGK.Modules.Basic
import AlgebraicFPP.ClassicalGoodRange
import AlgebraicFPP.OrthogonalAction
import AlgebraicFPP.GoodRangeComparison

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

/-- Good-range irreducibility, [KV95, Theorem 0.50], on the algebraic
pairs in the paper. We retain the presentation of the compact Levi
when the parabolic is supplied with one. -/
def GoodRangeAllPairs : Prop :=
  ∀ {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
    [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
    {A : Type} [CommRing A] [HopfAlgebra ℝ A] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
    (P : CartanPair A g) (K : CompactRealization A), P.AdjointDefinedOverReal →
    (∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1) →
    GoodRangeIrreducibility (R := ambientPresentation P K.linearlyReductive) P

theorem GoodRangeAllPairs.right (h : GoodRangeAllPairs) : ClassicalGoodRange := by
  intro g _ _ _ _ _ A _ _ _ P K hr hk
  apply goodRangeSimple_of_sectionThree (P := P) K.linearlyReductive
  intro B _ _ Q hb
  letI := ambientPresentation P K.linearlyReductive
  letI := restrictedPresentation Q hb
  exact h P K hr hk Q

end ClassicalFPP.ABPTV
