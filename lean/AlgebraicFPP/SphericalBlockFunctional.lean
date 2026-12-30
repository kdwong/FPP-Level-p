import AlgebraicFPP.SphericalRestrictedAction
import AlgebraicFPP.SphericalRestrictedCompact
import ClassicalFPP.SphericalMomentsGroupIntegral
import AlgebraicFPP.SphericalRankOne

/-! The normalized block functional from compact rotations and the parabolic decomposition. -/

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
local notation "Pts" => WithConv (B →ₐ[ℂ] ℂ)

open CompactHecke

include hB hκ in
/-- Integration over the active compact block gives a functional for
the exchanged exponent. Compact rotations, the polar coordinate and
the parabolic decomposition are specified on the coordinate ring. -/
theorem block_functional
    (τ : CompactType A) (a : (Fin τ.dim → ℂ) →ₗ[ℂ] (I → ℂ)) (i : Fin n)
    (hblock : ∀ p, PreservesComplement R τ a i (κ p))
    (q : LieSubalgebra ℂ l) (src χ : q → ℂ)
    (he : ∀ (U : q) v, F.value (X.lieAction U.val v) = src U * F.value v)
    (Λ : Module.Dual ℂ B) (h1 : Λ 1 = 1) (hΛ : IsLeftIntegral (toConv Λ))
    (z : B) {ι : Type} [Fintype ι] [Nonempty ι] (D : ι → AlgebraicGroupLieAlgebra ℂ B)
    (b : ι → B) (ha : ∀ i, compactLeftDifferential (D i) z = -(b i))
    (hb : ∑ i, b i * b i = z * (2-z))
    (hc : ∀ i, compactLeftDifferential (D i) (b i) = z-1)
    (hr : ∀ t : Pts, ∀ a, Λ (atPoint t.ofConv (inferInstance : TauCeti.Comodule ℂ B B) a) = Λ a)
    (hM : ∀ g ∈ M, ∃ t : Pts, (∀ p : Pts, (p*t).ofConv z = p.ofConv z) ∧
      ∀ p : Pts, ∃ m ∈ M, κ p.ofConv * g = m * κ (p*t).ofConv)
    {x : ℝ} (hx : 0 < x + Fintype.card ι)
    {J : Type} [Fintype J] (Y : J → AlgebraicGroupLieAlgebra ℂ B)
    (hq : ∀ Z : q, ∃ β : J → B, ∃ r : B,
      (∑ j, β j * compactLeftDifferential (Y j) z = z*r) ∧
      ∀ p : B →ₐ[ℂ] ℂ, ∃ U : q, R.pair.adjoint (κ p) Z.val =
        U.val + ∑ j, p (β j) • P.inclusion (coordinateTangentMap u (Y j)) ∧
        src U = p (χ Z • (1 : B) + (∑ j, compactLeftDifferential (Y j) (β j)) + (x : ℂ) • r)) :
    HasBlockFunctional F τ a i q χ := by
  obtain ⟨φ,hφ1,hφ⟩ := group_integral hB Λ h1 hΛ z D b ha hb hc hx
  let T := u.toCoalgHom.toLinearMap.comp F.embed
  refine ⟨φ.comp T,?_,?_,?_,?_⟩
  · change φ (u (F.embed F.spherical)) = 1
    rw [F.spherical_embed,map_one,hφ1]
  · intro g hg v
    obtain ⟨t,hz,ht⟩ := hM g hg
    exact F.continued_right hB u κ hκ Λ hr z g t hz ht hφ v
  · intro Z v
    obtain ⟨β,r,hz,h⟩ := hq Z
    change φ (u (F.embed (X.lieAction Z.val v))) = χ Z * φ (u (F.embed v))
    rw [F.restriction_action hB u κ hκ src he Y Z.val β _ h]
    exact integrate_field hB Λ hΛ z hφ Y β r hz (χ Z) (u (F.embed v))
  · intro v hv
    have hv' : u (F.embed v) = 0 := by
      apply hB
      intro p
      rw [hκ,hv _ (hblock p),map_zero]
    change φ (u (F.embed v)) = 0
    rw [hv',map_zero]

end CompactInduction
end SectionNine
end ClassicalFPP
