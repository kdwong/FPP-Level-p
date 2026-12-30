import SharedGK.Modules.Basic
import AlgebraicFPP.OrthogonalShortType
import AlgebraicFPP.ReflectionCompactLabel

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

/-- The occurrence direction of the branching formula, only on
partitions of length at most the number of planes. -/
def ShortBranching (M : Matrices D (m+1) odd) (hn : m+1 ≤ N) : Prop :=
  ∀ μ, Admissible N μ → column μ 1 ≤ m+1 → ∀ δ : CompactType A₀,
    M.RestrictedType hn μ δ →
      ∃ v : ((E₀).action δ.action).IntertwiningMap ((R.action (T.label μ).action).comp C.i),
        v.toLinearMap ≠ 0

/-- Exhaustion of the orthogonal types follows from the connected
compact weights and the two extensions differing by determinant. -/
theorem exhaustive_of_short (ht : T.det = C.cosets.det)
    (M : Matrices D (m+1) odd) (hD : D.HasKillingNorm)
    (U : CompactTorusMap D M.axes 1) (hN : N = 2*(m+1) + odd.toNat)
    (hn : m+1 ≤ N) (hb : ShortBranching R ha C T M hn) :
    ExhaustiveLabels R T.label := by
  letI := ambientPresentation P ha
  intro τ
  letI : Nontrivial (Fin τ.dim → ℂ) := τ.simple.1
  obtain ⟨c,hc⟩ := rational_compact_restriction R (E₀) (ReflectionPair.coordinateMap (E₀) R C)
    C.i (ReflectionPair.coordinate_point (E₀) R C) τ.action
  obtain ⟨δ,μ,hm,hs,⟨b,hb'⟩,hδ⟩ := M.exists_short_type hD U hN hn c
  obtain ⟨v,hv⟩ := hb μ hm hs δ hδ
  have hj : ∃ j : ((E₀).action δ.action).IntertwiningMap ((R.action τ.action).comp C.i),
      j.toLinearMap ≠ 0 := by
    rw [← hc]
    letI := c
    letI := δ.action
    exact ⟨(E₀).homEquiv δ.action c b,hb'⟩
  obtain ⟨j,hj'⟩ := hj
  rcases label_of_restriction R ha C T ht τ δ j hj' μ hm v hv with h|h
  · exact ⟨μ,hm,h⟩
  · exact ⟨complement μ,hm.complemented,h⟩

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
