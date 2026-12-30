import SharedGK.Modules.Basic
import AlgebraicFPP.OrthogonalExhaustion
import AlgebraicFPP.OrthogonalPartitionOfType
import AlgebraicFPP.OrthogonalLabelUniqueness
import AlgebraicFPP.RealRestrictionRows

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

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {S : GKCoordinates (ℂ ⊗[ℝ] A) l} (R : S.Presentation)
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
  (C : ReflectionPair (ambient P ha) R.pair)
local notation "E₀" => ambientPresentation P ha

variable {π : (Fin N → ℕ) → CompactType A}


variable {W : Type} [AddCommGroup W] [Module ℂ W] {σ : RationalRepresentation A W}
  (T : OrthogonalTypes R σ N)

/-- The connected branching bound, including both signs on a full
even partition, follows from occurrence on short partitions. -/
theorem restriction_of_short (ht : T.det = C.cosets.det)
    (M : Matrices D (m+1) odd) (hD : D.HasKillingNorm)
    (U : CompactTorusMap D M.axes 1) (hN : N = 2*(m+1) + odd.toNat)
    (hn : m+1 ≤ N) (hb : ShortBranching R ha C T M hn) :
    OrthogonalRestriction R ha C M hn T.label := by
  letI := ambientPresentation P ha
  intro τ hτ δ j hj
  obtain ⟨μ,hm,hs,hμ⟩ := M.partition_of_type hD U hN hn δ
  obtain ⟨v,hv⟩ := hb μ hm hs δ hμ
  rcases label_of_restriction R ha C T ht (T.label τ) δ j hj μ hm v hv with e|e
  · exact (orthogonal_label_unique R T hm hτ (Classical.choice e)) ▸ hμ
  have he := orthogonal_label_unique R T hm.complemented hτ (Classical.choice e)
  subst τ
  have hr := restrict_complement hn hm
  cases odd with
  | false =>
    change M.Constituent (restrictRow hn (complement μ)) δ
    rw [hr]
    exact hμ
  | true =>
    change D.IsHighestWeight δ (weight M.q (row (restrictRow hn (complement μ))))
    rw [hr]
    exact hμ

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
