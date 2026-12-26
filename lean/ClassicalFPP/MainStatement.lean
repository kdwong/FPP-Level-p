import ClassicalFPP.RationalFirstLevel
import ClassicalFPP.WeaklyGoodRealization

noncomputable section

open LieAlgebra
open scoped TensorProduct

namespace ClassicalFPP

universe a b v

variable {G₀ : Type b} [CommRing G₀] [HopfAlgebra ℝ G₀]
  [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G₀)]
  [IsKilling ℂ (ℂ ⊗[ℝ] AlgebraicGroupLieAlgebra ℝ G₀)]

/-- The first-level statement for an algebraic Cartan pair of a classical
real group. This declaration specifies the statement of the theorem. -/
def FirstLevelIndefinitenessStatement (G : ClassicalLinearRealGroup G₀) : Prop :=
  letI := G.simple
  ∀ (K₀ : Type a) [CommRing K₀] [HopfAlgebra ℝ K₀]
    (P : CartanPair K₀ (AlgebraicGroupLieAlgebra ℝ G₀))
    (D : CompactWeightData P)
    (C : PositiveCartan (ℂ ⊗[ℝ] AlgebraicGroupLieAlgebra ℝ G₀))
    (V : Type v) [AddCommGroup V] [Module ℂ V]
    (X : HarishChandraAction P V) (H : X.InvariantHermitianForm) (Λ : C.DominantRealParameter),
    X.IsIrreducible →
    H.Nondegenerate →
    X.HasInfinitesimalCharacter Λ.centralCharacter →
    (¬ X.HasProperWeaklyGoodRangeRealization) →
    Λ.OutsideFPP →
    IndefiniteOn H.toForm (X.firstNoncompactLevel D)

end ClassicalFPP
