import ClassicalFPP.SectionThreeAlgebraicCompactDerivatives
import AlgebraicFPP.SphericalFrobenius

/-! Compact differentiation in the function realization of the spherical series. -/

noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV SectionNine

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} {R : P.Presentation}
  {n : ℕ} {ν : Fin (n+1) → ℝ} {d : ℝ} {τ : CompactType A}

namespace SectionNine
open Descent

local notation "I" => Fin (n+1)
local notation "S" => Equiv.Perm I

namespace CompactInduction
open RationalComodule WithConv
variable {M : Subgroup R.K} {X : GK.{0} R.pair} (F : CompactInduction R M X)
local notation "B₀" => ℂ ⊗[ℝ] A

open TauCeti.Comodule Langlands.LinearAlgebraicGroups

/-- A regular function in the compact realization is the matrix coefficient
of evaluation at the identity. -/
theorem embed_coefficient (w : X.V) :
    letI := (Representations.coaction (P := P) (R := R) X)
    F.embed w = matrixCoefficient (C := ℂ ⊗[ℝ] A) F.value w := by
  letI := (Representations.coaction (P := P) (R := R) X)
  apply R.separates
  intro p
  obtain ⟨k,rfl⟩ := R.point_surjective p
  rw [← F.value_at]
  have h := matrixCoefficient_atPoint (Representations.coaction (P := P) (R := R) X)
    (R.pointsEquiv k) F.value w
  rw [show (R.pointsEquiv k).ofConv = R.point k from rfl, ← R.action_apply,Representations.action_coaction] at h
  exact h.symm

/-- Differentiating on the left is the Lie action before evaluation
at the identity on the compact translate. -/
theorem embed_differential (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
    (w : X.V) (k : R.K) :
    R.point k (compactLeftDifferential D (F.embed w)) =
      F.value (X.lieAction (P.inclusion D) (X.compactAction k w)) := by
  let N : Representations.{0} P := X
  letI := N.coaction
  rw [F.embed_coefficient,compactLeftDifferential_matrixCoefficient N.coaction]
  have h := matrixCoefficient_atPoint N.coaction (R.pointsEquiv k)
    (F.value.comp (lieAction X.V D)) w
  rw [show (R.pointsEquiv k).ofConv = R.point k from rfl, ← R.action_apply] at h
  rw [show R.action N.coaction = X.compactAction from N.action_coaction] at h
  change _ = F.value (N.action (P.inclusion D) _)
  rw [N.differential]
  exact h

/-- The decomposition into compact and parabolic summands determines
the action of any Lie algebra element at a compact point. -/
theorem embed_action {q : LieSubalgebra ℂ l} (χ : q → ℂ)
    (he : ∀ (U : q) v, F.value (X.lieAction U.val v) = χ U * F.value v)
    {ι : Type} [Fintype ι] (D : ι → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
    (Z : l) (k : R.K) (U : q) (b : ι → ℂ)
    (hs : R.pair.adjoint k Z = U.val + ∑ i, b i • P.inclusion (D i))
    (w : X.V) :
    R.point k (F.embed (X.lieAction Z w)) = χ U * R.point k (F.embed w) +
      ∑ i, b i * R.point k (compactLeftDifferential (D i) (F.embed w)) := by
  rw [← F.value_at, X.isGK.2.1, hs]
  simp only [map_add,LinearMap.add_apply,map_sum,map_smul,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul,he,F.value_at,F.embed_differential]

end CompactInduction
end SectionNine
end ClassicalFPP
