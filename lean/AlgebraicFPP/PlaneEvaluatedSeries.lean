import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneTangentWeight
import AlgebraicFPP.PlaneSeriesGeometry
import AlgebraicFPP.OrdinaryLeviTangent
import AlgebraicFPP.RealAllPlaneSeries

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {n : ℕ} {a b : Fin n → ℝ} {μ : Fin n → ℕ} {i j : Fin n}
variable {odd : Bool} {v r : Fin n → ℝ} {m : ℕ}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
local notation "J" => Fin odd.toNat ⊕ Fin n ⊕ Fin n
namespace Matrices




open ABPTV CategoryTheory Langlands.HarishChandra
variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]

open SectionFour OrdinaryInduction
variable [R : P.pairCoordinates.Presentation]

open RealPlane PlaneSigns
open Langlands.LinearAlgebraicGroups

/-- The real series in which the pairs of equal exponents and opposite
parity are still realized by ordinary induction. -/
def IsInducedPlaneSubquotient (M : Matrices D (m+1) false) (ℓ : Fin (m+1) → ℕ)
    (X : GK.{0} R.pair) : Prop :=
  ∃ (B l : Type) (_ : CommRing B) (_ : HopfAlgebra ℂ B) (_ : LieRing l) (_ : LieAlgebra ℂ l)
    (L : GKCoordinates B l) (_ : L.Presentation) (N : NormalizedData P.pairCoordinates L)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)
    (j : Fin (m+1) → planeLie →ₗ⁅ℂ⁆ l) (t : D.h → AlgebraicGroupLieAlgebra ℂ B),
    InducedPlanes j ℓ Z ∧ (χ.value : B) = 1 ∧
    (∀ H, (N.parabolicData.parabolicPair.inclusion (t H)).val = H.val.val) ∧
    (∀ H, L.inclusion (t H) = ∑ i, M.q H i • j i planeH) ∧
    N.parabolicData.parabolic.toSubmodule ⊔ P.pairCoordinates.inclusion.range.toSubmodule = ⊤ ∧
    X.IsSubquotient ((N.parameterFunctor χ P.preservesBracket).obj Z)

/-- The ordinary realization gives all orientations, with the product
of signs unchanged by the action of the compact Levi. -/
theorem IsInducedPlaneSubquotient.all_signs {M : Matrices D (m+1) false}
    {ℓ : Fin (m+1) → ℕ} {X : GK.{0} R.pair}
    (h : M.IsInducedPlaneSubquotient (R := R) ℓ X) (hℓ : ∀ i, 0 < ℓ i) :
    M.IsAllPlaneSubquotient (R := R) ℓ X := by
  obtain ⟨B,l,b₀,b₁,l₀,l₁,L,r,N,χ,Z,j,t,hj,hχ,ht,hp,hs,hX⟩ := h
  obtain ⟨e,ha,hw⟩ := hj.basis hℓ
  have hi (H : D.h) : H.val.val ∈ N.parabolicData.parabolic := by
    rw [← ht H]
    exact Subtype.property _
  refine ⟨B,l,b₀,b₁,l₀,l₁,L,r,N,χ,Z,e,hi,ha,hs,?_,hX⟩
  intro H s a
  have he : (⟨H.val.val,hi H⟩ : N.parabolicData.parabolic) =
      N.parabolicData.parabolicPair.inclusion (t H) := Subtype.ext (ht H).symm
  rw [he,N.inducing_compact_differential χ Z hχ]
  exact weight_of_axes Z.lieAction (fun i ↦ j i planeH) e hw (M.q H) _ (hp H) s a

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
