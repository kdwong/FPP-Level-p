import AlgebraicFPP.SphericalRestriction
import ClassicalFPP.SphericalMomentsPullback
import ClassicalFPP.SphericalMomentsCompact

/-! Restriction of the infinitesimal action to a compact rank-one subgroup. -/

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

open SphericalMoments
variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (hB : AlgebraicPointsSeparate B) (u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B)
  (κ : (B →ₐ[ℂ] ℂ) → R.K) (hκ : ∀ (p : B →ₐ[ℂ] ℂ) f, p (u f) = R.point (κ p) f)

include hκ in
theorem restrict_rotation (D : AlgebraicGroupLieAlgebra ℂ B) (p : B →ₐ[ℂ] ℂ) (f : (B₀)) :
    p (rotation hB D (u f)) = R.point (κ p)
      (compactLeftDifferential (coordinateTangentMap u D) f) := by
  change p (compactLeftDifferential D (u f)) = _
  rw [← pullback_derivative,hκ]

include hκ in
/-- At each point, separate the compact tangent directions from the
parabolic summand of the translated element. The parabolic summand
contributes a multiplication operator. -/
theorem restriction_action {q : LieSubalgebra ℂ l} (χ : q → ℂ)
    (he : ∀ (U : q) v, F.value (X.lieAction U.val v) = χ U * F.value v)
    {ι : Type} [Fintype ι] (D : ι → AlgebraicGroupLieAlgebra ℂ B)
    (Z : l) (b : ι → B) (a : B)
    (h : ∀ p : B →ₐ[ℂ] ℂ, ∃ U : q, R.pair.adjoint (κ p) Z =
        U.val + ∑ i, p (b i) • P.inclusion (coordinateTangentMap u (D i)) ∧
        χ U = p a)
    (v : X.V) :
    u (F.embed (X.lieAction Z v)) =
      a * u (F.embed v) + SphericalMoments.field (fun i ↦ rotation hB (D i)) b
        (u (F.embed v)) := by
  apply hB
  intro p
  obtain ⟨U,hU,hχ⟩ := h p
  rw [hκ,F.embed_action χ he (fun i ↦ coordinateTangentMap u (D i)) Z (κ p) U
    (fun i ↦ p (b i)) hU,hχ,map_add,map_mul,hκ,field_apply,map_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ by
    rw [map_mul,restrict_rotation hB u κ hκ])

end CompactInduction
end SectionNine
end ClassicalFPP
