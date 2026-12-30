import AlgebraicFPP.SphericalLogarithmicDerivative
import AlgebraicFPP.SphericalExchange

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

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {ι : Type} [Fintype ι]
local notation "Mat" => Matrix T T ℂ
local notation "Big" => Matrix (T ⊕ T) (T ⊕ T) ℂ


include hκ in
/-- The divergence of the parabolic correction depends only on the two
diagonal blocks of the conjugated Lie algebra element. -/
theorem lowerFunction_divergence (W : l →ₗ[ℂ] Big) (Z : l) (E G : ι → Mat)
    (D : ι → AlgebraicGroupLieAlgebra ℂ B)
    (hd : ∀ j Y, W ⁅P.inclusion (coordinateTangentMap u (D j)), Y⁆ =
      generator (E j) (G j) * W Y - W Y * generator (E j) (G j))
    (h : ∀ j, E j*G j=1) (h' : ∀ j, G j*E j=1)
    (p : B →ₐ[ℂ] ℂ) :
    let Y := W (R.pair.adjoint (κ p) Z)
    p (∑ j, compactLeftDifferential (D j) (lowerFunction u P W Z (E j))) =
      (Fintype.card ι : ℂ) * (Matrix.trace Y.toBlocks₁₁ / (Fintype.card T : ℂ) -
        Matrix.trace Y.toBlocks₂₂ / (Fintype.card T : ℂ)) := by
  simp only [map_sum,lowerFunction_rotation u κ hκ,hd]
  exact lower_divergence E G _ h h'

include hκ in
/-- The divergence and logarithmic derivative account for precisely
the change in the normalized inducing character. -/
theorem lowerFunction_character (W : l →ₗ[ℂ] Big) (Z : l) (E G : ι → Mat)
    (D : ι → AlgebraicGroupLieAlgebra ℂ B)
    (hd : ∀ j Y, W ⁅P.inclusion (coordinateTangentMap u (D j)), Y⁆ =
      generator (E j) (G j) * W Y - W Y * generator (E j) (G j))
    (h : ∀ j, E j*G j=1) (h' : ∀ j, G j*E j=1)
    (p : B →ₐ[ℂ] ℂ) (ν : I → ℝ) (σ : S) (i : Fin n)
    (a b : I → ℂ) (hs : ∀ j, j ≠ i.castSucc → j ≠ i.succ → b j = a j)
    (ht : b i.castSucc + b i.succ = a i.castSucc + a i.succ)
    (h₁ : Matrix.trace (W (R.pair.adjoint (κ p) Z)).toBlocks₁₁ / (Fintype.card T : ℂ) =
        b i.castSucc)
    (h₂ : Matrix.trace (W (R.pair.adjoint (κ p) Z)).toBlocks₂₂ / (Fintype.card T : ℂ) =
        b i.succ) :
    normalizedExponent (Fintype.card ι) ν (exchange σ i) b =
      p (normalizedExponent (Fintype.card ι) ν σ a • (1 : B) +
        (∑ j, compactLeftDifferential (D j) (lowerFunction u P W Z (E j))) +
        (polarExponent (Fintype.card ι) ν σ i : ℂ) • polarLog u P W Z (a i.castSucc)) := by
  rw [normalizedExponent_exchange _ ν σ i a b hs ht,map_add,map_add,map_smul,map_one,
    smul_eq_mul,mul_one,map_smul,smul_eq_mul,lowerFunction_divergence u κ hκ W Z E G D hd h h' p,
    polarLog_point u κ hκ,h₁,h₂,Complex.ofReal_natCast]

end CompactInduction
end SectionNine
end ClassicalFPP
