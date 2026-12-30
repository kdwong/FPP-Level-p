import AlgebraicFPP.LeftWeaklyGood
import AlgebraicFPP.Main

/-! The first-level assertion with normalized left cohomological induction. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.ABPTV
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀}


variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (ha : RationalComodule.IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
  (D : CompactWeightData P) (C : PositiveCartan (ℂ ⊗[ℝ] g₀))

local notation "R" => ambientPresentation P ha

/-- The first-level conclusion for every irreducible Hermitian object of the given pair. -/
def LeftFirstLevelAssertion : Prop :=
  ∀ (X : HC.{0} (ambient P ha)) (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ)
    (Λ : C.DominantRealParameter), Simple X → HermitianOn R X H →
    HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter →
    ¬ HasProperLeftWeaklyGood ha X → Λ.OutsideFPP →
    IndefiniteOn H (firstLevel R D X)

/-- Replacing the induction functor does not change the first-level assertion. -/
theorem leftFirstLevelAssertion_iff :
    LeftFirstLevelAssertion ha D C ↔ FirstLevelAssertion ha D C := by
  simp only [LeftFirstLevelAssertion, FirstLevelAssertion, hasProperLeftWeaklyGood_iff]

/-- Theorem 1.1 for the prescribed maximal compact subgroup of the real form.
Finite generation and linear reductivity of its compact coordinate algebra
follow from the subgroup and hence do not enter as additional hypotheses. -/
def LeftTheorem11 (G₀ : Type) [CommRing G₀] [HopfAlgebra ℝ G₀]
    [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G₀)]
    (G : ClassicalLinearRealGroup G₀) : Prop :=
  letI := G.simple
  ∀ (K₀ : Type) [CommRing K₀] [HopfAlgebra ℝ K₀]
    (P : CartanPair K₀ (AlgebraicGroupLieAlgebra ℝ G₀))
    (D : CompactWeightData P),
    letI := P.complex_isKilling
    ∀ (C : PositiveCartan (ℂ ⊗[ℝ] AlgebraicGroupLieAlgebra ℝ G₀)),
    ∀ h : G.HasCompactPair P, D.HasKillingNorm →
      letI := ClassicalLinearRealGroup.HasCompactPair.finite_type (G := G) h
      LeftFirstLevelAssertion (ClassicalLinearRealGroup.HasCompactPair.reductive (G := G) h) D C

/-- The two formulations of Theorem 1.1 have the same hypotheses on
the classical group, its compact pair, and the infinitesimal character. -/
theorem leftTheorem11_iff {G₀ : Type} [CommRing G₀] [HopfAlgebra ℝ G₀]
    [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G₀)]
    (G : ClassicalLinearRealGroup G₀) : LeftTheorem11 G₀ G ↔ Theorem11 G₀ G := by
  simp only [LeftTheorem11, Theorem11, leftFirstLevelAssertion_iff]

end ClassicalFPP.ABPTV
