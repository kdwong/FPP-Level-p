import SharedGK.Modules.Basic
import AlgebraicFPP.RealRestrictedLowest
import AlgebraicFPP.RealLowestPartition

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


/-- On restriction to the connected group at least one constituent
is labelled by a short partition. The last coordinate may have either
sign when the matrix size is even. -/
theorem exists_short_type [P.pairCoordinates.Presentation] (M : Matrices D (m+1) odd)
    (hD : D.HasKillingNorm) (U : CompactTorusMap D M.axes 1)
    (hN : N = 2*(m+1) + odd.toNat) (hn : m+1 ≤ N)
    {V : Type} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (c : RationalRepresentation A₀ V) :
    ∃ (δ : CompactType A₀) (μ : Fin N → ℕ), Admissible N μ ∧
      column μ 1 ≤ m+1 ∧ δ.Occurs c ∧ M.RestrictedType hn μ δ := by
  cases odd with
  | true =>
    obtain ⟨δ,μ,hm,hs,hl,hδ⟩ := M.exists_odd_partition hD U hN c
    rw [planeRow_restrictRow hN hn hm hs] at hδ
    exact ⟨δ,μ,hm,hs,hl.1,hδ⟩
  | false =>
    obtain ⟨δ,μ,hm,hs,hl,hδ⟩ := M.exists_even_partition hD U hN hn c
    exact ⟨δ,μ,hm,hs,hl.1,hδ⟩

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
