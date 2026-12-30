import AlgebraicFPP.SphericalMatrixAdjoint
import AlgebraicFPP.SphericalPolarStabilizer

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


open ActiveBlock
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ

open CompactHecke

include hB hκ in
/-- A normalized exchange functional on the algebraic principal series
in matrix Lie algebra coordinates. Only the two active summands enter
the infinitesimal rotation formulas. -/
theorem active_integral [Nonempty ι]
    (L : l ≃ₗ⁅ℂ⁆ (Full)) (ν : I → ℝ) (σ : S) (i : Fin n)
    (E G : ι → Mat) (D : ι → AlgebraicGroupLieAlgebra ℂ B)
    (hsup : ∀ j, Supported i (L (P.inclusion (coordinateTangentMap u (D j)))))
    (hrot : ∀ j, compress i (L (P.inclusion (coordinateTangentMap u (D j)))) =
      generator (E j) (G j))
    (hinv : ∀ j, E j*G j=1) (hinv' : ∀ j, G j*E j=1)
    (hf : ∀ C : Mat, ∑ j, (Matrix.trace (E j*C) / (Fintype.card T : ℂ)) • G j = C)
    (he : ∀ C : Mat, ∑ j, (Matrix.trace (C*G j) / (Fintype.card T : ℂ)) • E j = C)
    (hone : ∀ p, matrixAdjoint R L (κ p) 1 = 1)
    (hpair : ∀ p, matrixAdjoint R L (κ p) (pairAxis T i) = pairAxis T i)
    (haxis : ∀ p j, j ≠ i.castSucc → j ≠ i.succ →
      matrixAdjoint R L (κ p) (axis T j) = axis T j)
    (hdir : ∀ p, Supported i (matrixAdjoint R L (κ p) (direction T i)))
    (hpolar : ∀ p, let X := compress i (matrixAdjoint R L (κ p) (direction T i))
                   X.toBlocks₁₁ = height X • (1 : Mat) ∧
                   X.toBlocks₂₂ = -height X • (1 : Mat) ∧ X * X = 1 ∧
                   ∀ j, Matrix.trace (X.toBlocks₁₂ * G j) =
                     Matrix.trace (E j * X.toBlocks₂₁))
    (Λ : Module.Dual ℂ B) (h1 : Λ 1 = 1) (hΛ : IsLeftIntegral (toConv Λ))
    (hR : ∀ t : Pts, ∀ b, Λ (atPoint t.ofConv (inferInstance : TauCeti.Comodule ℂ B B) b) = Λ b)
    (hm : ∀ m ∈ M, R.pair.adjoint m (L.symm (direction T i)) = L.symm (direction T i))
    (hm' : ∀ m ∈ M, ∃ t : Pts, κ t.ofConv = m)
    (τ : CompactType A) (b : (Fin τ.dim → ℂ) →ₗ[ℂ] (I → ℂ))
    (hblock : ∀ p, PreservesComplement R τ b i (κ p))
    (hν : Antitone ν) (hi : Falls σ i)
    (hF : ∀ (U : upperBlocks L) v, F.value (X.lieAction U.val v) =
      normalizedExponent (Fintype.card ι) ν (exchange σ i) (blockCharacter L U.val) * F.value v) :
    HasBlockFunctional F τ b i (upperBlocks L)
      (fun Z ↦ normalizedExponent (Fintype.card ι) ν σ (blockCharacter L Z.val)) := by
  let W := (compress i).comp L.toLinearEquiv.toLinearMap
  let H := L.symm (direction T i)
  let r := (ActiveBlock.adjacent T i).comap L.toLieHom
  let e := fun p ↦ matrixAdjoint R L (κ p)
  have hY (p) (Y : l) : e p (L Y) = L (R.pair.adjoint (κ p) Y) :=
    matrixAdjoint_image R L (κ p) Y
  have hD (j : ι) (Y : l) : W ⁅P.inclusion (coordinateTangentMap u (D j)), Y⁆ =
      generator (E j) (G j) * W Y - W Y * generator (E j) (G j) := by
    change compress i (L ⁅_, Y⁆) = _
    rw [L.map_lie]
    exact (hsup j).bracket_generator (hrot j) (L Y)
  have hM := polarFunction_stabilizer u κ hκ W H hm hm'
  refine F.matrix_integral hB u κ hκ W H E G D hD hinv hinv' hf hrot
    (upperBlocks L) r (fun Y h hz ↦ triangular_of_lower i (X := L Y) h hz)
    (fun j ↦ (hsup j).adjacent_mem) (blockCharacter L)
    (fun j ↦ (hsup j).diagonal_generator (hrot j)) ν σ i ?_ ?_
    (fun Y _ ↦ upper_trace i (L Y)) (fun Y _ ↦ lower_trace i (L Y)) ?_ he
    (fun p ↦ (hpolar p).2.2.2) (fun p ↦ (hpolar p).1)
    (fun p ↦ (hpolar p).2.1) (fun p ↦ (hpolar p).2.2.1) ?_ ?_
    Λ h1 hΛ hR hM τ b hblock hν hi hF
  · intro Z p j hj hj'
    have h := fixed_diagonal (e p) (hone p) j (haxis p j hj hj') (L Z.val)
    rw [hY] at h
    exact h
  · intro Z p
    have h := fixed_pair_sum (e p) (hone p) i (hpair p) (L Z.val)
    rw [hY] at h
    exact h
  · intro Z p
    have h := triangular_image i (e p) (hpair p) (haxis p) (L Z.val) Z.property
    rw [hY] at h
    exact h
  · intro Z p
    have h := transported_grading i (e p) (hpair p) (hdir p) (L Z.val) Z.property
    rw [hY] at h
    exact h
  · intro Z p
    have h := grading_trace_upper (e p) (direction_supported i) (hdir p)
      (direction_compress i) (L Z.val) (fixed_pair_trace (e p) (hone p) i (hpair p) (L Z.val))
    rw [hY] at h
    exact h

end CompactInduction
end SectionNine
end ClassicalFPP
