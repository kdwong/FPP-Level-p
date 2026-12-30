import SharedGK.Modules.Basic
import AlgebraicFPP.RestrictedWeightOccurrence
import AlgebraicFPP.OrthogonalShortType

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {n m : ℕ} {odd : Bool}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
namespace Matrices

open CategoryTheory Langlands.HarishChandra ABPTV
variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  {N : ℕ}


/-- All compact types of the connected group have the asserted
orthogonal weights for some partition of length at most the rank. -/
theorem partition_of_type [P.pairCoordinates.Presentation] (M : Matrices D (m+1) odd)
    (hD : D.HasKillingNorm) (U : CompactTorusMap D M.axes 1)
    (hN : N = 2*(m+1) + odd.toNat) (hn : m+1 ≤ N) (τ : CompactType A₀) :
    ∃ μ, Admissible N μ ∧ column μ 1 ≤ m+1 ∧ M.RestrictedType hn μ τ := by
  letI : Nontrivial (Fin τ.dim → ℂ) := τ.simple.1
  obtain ⟨δ,μ,hm,hs,ho,hδ⟩ := M.exists_short_type hD U hN hn τ.action
  refine ⟨μ,hm,hs,?_⟩
  cases odd with
  | true => exact CompactWeightData.highest_of_simple_occurrence ho hδ
  | false =>
    change M.Constituent (restrictRow hn μ) δ at hδ
    change M.Constituent (restrictRow hn μ) τ
    rcases hδ with h|⟨h₁,h₂⟩
    · exact Or.inl (CompactWeightData.highest_of_simple_occurrence ho h)
    · exact Or.inr ⟨h₁,CompactWeightData.highest_of_simple_occurrence ho h₂⟩

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
