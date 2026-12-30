import AlgebraicFPP.SphericalCompactExchange
import ClassicalFPP.SphericalActiveQuaternionOrbit
import ClassicalFPP.SphericalActiveSkewRotations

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

local notation "T" => Fin 2
local notation "Mat" => Matrix T T ℂ
local notation "Big" => Matrix (T ⊕ T) (T ⊕ T) ℂ


open ActiveBlock
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ

open CompactHecke
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [FiniteDimensional ℂ l]
  (K : CompactRealization A) (Γ : PairConjugation P)
  (hΓ : Γ.coordinate = CoordinateConjugation.complexification A)

include K hΓ in
/-- The normalized exchange for adjacent quaternionic lines. The compact Lie
algebra is described by its skew matrices in the given coordinates. -/
theorem quaternionic_exchange
    (L : l ≃ₗ⁅ℂ⁆ (Full)) (ν : I → ℝ) (σ : S) (i : Fin n)
    (haxis : ∀ j, Γ.lie (L.symm (axis T j)) = L.symm (axis T j))
    (hm : ∀ m ∈ M, ∀ j, matrixAdjoint R L m (axis T j) = axis T j)
    (hsk : ∀ X : Full, (∀ j k, (entry X j k).adjugate = -entry X k j) →
      ∃ D, L (P.inclusion D) = X)
    (hsym : ∀ k : R.K, ∀ a b, (entry (matrixAdjoint R L k (direction T i)) a b).adjugate =
      entry (matrixAdjoint R L k (direction T i)) b a)
    (τ : CompactType A) (b : (Fin τ.dim → ℂ) →ₗ[ℂ] (I → ℂ))
    (Y : (Fin τ.dim → ℂ) → l)
    (hY : ∀ k w, R.pair.adjoint k (Y w) = Y (R.action τ.action k w))
    (hb : ∀ w, b w = blockCharacter L (Y w))
    (hν : Antitone ν) (hi : Falls σ i)
    (hF : ∀ (U : upperBlocks L) v, F.value (X.lieAction U.val v) =
      normalizedExponent (Fintype.card (Fin 4)) ν (exchange σ i) (blockCharacter L U.val) * F.value v) :
    HasBlockFunctional F τ b i (upperBlocks L)
      (fun Z ↦ normalizedExponent (Fintype.card (Fin 4)) ν σ (blockCharacter L Z.val)) := by
  refine F.compact_exchange K Γ hΓ L ν σ i haxis hm quaternionUnit (fun a ↦ (quaternionUnit a).adjugate)
    quaternionUnit_right quaternionUnit_left quaternionUnit_lower quaternionUnit_upper
    (fun a ↦ hsk _ (quaternionic_rotation_skew i a)) ?_ τ b Y hY hb hν hi hF
  intro k e hp ha
  exact quaternionic_orbit (matrixAdjoint R L k) i hp ha (hsym k)

end CompactInduction
end SectionNine
end ClassicalFPP
