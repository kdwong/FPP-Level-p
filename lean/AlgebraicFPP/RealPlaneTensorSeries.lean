import SharedGK.Modules.Basic
import AlgebraicFPP.OrdinaryLeviTangent
import AlgebraicFPP.RealPlaneTensorAction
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

/-- The standard module with real discrete planes, including planes
of absolute weight one, before taking any orientation summand. The
compact torus is specified by its map on tangent spaces. -/
def IsPlaneTensorSubquotient (M : Matrices D (m+1) false) (ℓ : Fin (m+1) → ℕ)
    (X : GK.{0} R.pair) : Prop :=
  ∃ (B l : Type) (_ : CommRing B) (_ : HopfAlgebra ℂ B) (_ : LieRing l) (_ : LieAlgebra ℂ l)
    (L : GKCoordinates B l) (_ : L.Presentation) (N : NormalizedData P.pairCoordinates L)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)
    (p : Fin (m+1) → l →ₗ⁅ℂ⁆ planeLie)
    (c : Fin (m+1) → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B)
    (ψ : GroupLike ℂ B) (t : D.h → AlgebraicGroupLieAlgebra ℂ B),
    Nonempty (DiscretePlaneTensorRealization Z ℓ p c ψ) ∧
    (χ.value : B) = 1 ∧
    (∏ i, c i planeOrthogonalGenericMatrix.det) = 1 ∧
    (∀ H, (N.parabolicData.parabolicPair.inclusion (t H)).val = H.val.val) ∧
    (∀ H i, p i (L.inclusion (t H)) = M.q H i • planeH) ∧
    N.parabolicData.parabolic.toSubmodule ⊔ P.pairCoordinates.inclusion.range.toSubmodule = ⊤ ∧
    X.IsSubquotient ((N.parameterFunctor χ P.preservesBracket).obj Z)

/-- Passage from plane coefficients to the weights of all orientations
in the compact picture on p. 67. -/
theorem IsPlaneTensorSubquotient.all_signs {M : Matrices D (m+1) false}
    {ℓ : Fin (m+1) → ℕ} {X : GK.{0} R.pair}
    (h : M.IsPlaneTensorSubquotient (R := R) ℓ X) (hℓ : ∀ i, 0 < ℓ i) :
    M.IsAllPlaneSubquotient (R := R) ℓ X := by
  obtain ⟨B,l,b₀,b₁,l₀,l₁,L,r,N,χ,Z,p,c,ψ,t,⟨T⟩,hχ,hd,ht,hp,hs,hX⟩ := h
  have hc (b : B →ₐ[ℂ] ℂ) : ∏ i, b (c i planeOrthogonalGenericMatrix.det) = 1 := by
    rw [← map_prod,hd,map_one]
  have hi (H : D.h) : H.val.val ∈ N.parabolicData.parabolic := by
    rw [← ht H]
    exact Subtype.property _
  refine ⟨B,l,b₀,b₁,l₀,l₁,L,r,N,χ,Z,signedBasis T.basis,hi,
    tensor_plane_actions T hℓ hc,hs,?_,hX⟩
  intro H s a
  have he : (⟨H.val.val,hi H⟩ : N.parabolicData.parabolic) =
      N.parabolicData.parabolicPair.inclusion (t H) := Subtype.ext (ht H).symm
  rw [he,N.inducing_compact_differential χ Z hχ]
  exact tensor_cartan T (M.q H) _ (hp H) s a

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
