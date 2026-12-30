import AlgebraicFPP.CharacterDifferential
import ClassicalFPP.SphericalMomentsPullback
import ClassicalFPP.SphericalMomentsCompact
import ClassicalFPP.SphericalMomentsFields

/-! The normalized compact coefficient on a subgroup. -/
noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule WithConv TauCeti.Comodule Langlands.LinearAlgebraicGroups
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} {R : P.Presentation} {X : HC.{0} R.pair}

namespace CharacterCoefficient
variable (F : CharacterCoefficient R X)
open RationalComodule
open SphericalMoments
variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (hB : AlgebraicPointsSeparate B) (u : A →ₐc[ℂ] B)
  (κ : (B →ₐ[ℂ] ℂ) → R.K) (hκ : ∀ (p : B →ₐ[ℂ] ℂ) f, p (u f) = R.point (κ p) f)

local notation "Pts" => WithConv (B →ₐ[ℂ] ℂ)

include hB hκ in
theorem restricted_action {q : LieSubalgebra ℂ g} (χ : q → ℂ)
    (he : ∀ (U : q) v, F.value (X.obj.lieAction U.val v) = χ U * F.value v)
    {ι : Type} [Fintype ι] (D : ι → AlgebraicGroupLieAlgebra ℂ B)
    (Z : g) (b : ι → B) (a : B)
    (h : ∀ p : B →ₐ[ℂ] ℂ, ∃ U : q, R.pair.adjoint (κ p) Z =
        U.val + ∑ i, p (b i) • P.inclusion (coordinateTangentMap u (D i)) ∧
        χ U + ∑ i, p (b i) * F.weight (coordinateTangentMap u (D i)) = p a)
    (v : X.obj.V) :
    u (F.normalizedCoefficient (X.obj.lieAction Z v)) =
      a * u (F.normalizedCoefficient v) + SphericalMoments.field (fun i ↦ rotation hB (D i)) b
        (u (F.normalizedCoefficient v)) := by
  apply hB
  intro p
  obtain ⟨U,hU,hχ⟩ := h p
  rw [hκ,F.normalized_action χ he (fun i ↦ coordinateTangentMap u (D i)) Z (κ p) U
    (fun i ↦ p (b i)) hU,hχ,map_add,map_mul,hκ,field_apply,map_sum]
  refine congrArg (p a * R.point (κ p) (F.normalizedCoefficient v) + ·) ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul]
  change _ = p (b i) * p (compactLeftDifferential (D i) (u (F.normalizedCoefficient v)))
  rw [← pullback_derivative,hκ]

end CharacterCoefficient
end ClassicalFPP.ABPTV
