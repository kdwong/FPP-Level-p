import AlgebraicFPP.SphericalActiveIntegral
import AlgebraicFPP.SphericalActiveStabilizer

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
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [FiniteDimensional ℂ l]
  (K : CompactRealization A) (Γ : PairConjugation P)
  (hΓ : Γ.coordinate = CoordinateConjugation.complexification A)

include K hΓ in
/-- The exchange functional is obtained from the common stabilizer of the
merged diagonal projections. Its invariance and normalization follow from
the compact group and the real structure. -/
theorem compact_exchange [Nonempty ι]
    (L : l ≃ₗ⁅ℂ⁆ (Full)) (ν : I → ℝ) (σ : S) (i : Fin n)
    (haxis : ∀ j, Γ.lie (L.symm (axis T j)) = L.symm (axis T j))
    (hm : ∀ m ∈ M, ∀ j, matrixAdjoint R L m (axis T j) = axis T j)
    (E G : ι → Mat)
    (hinv : ∀ j, E j*G j=1) (hinv' : ∀ j, G j*E j=1)
    (hf : ∀ C : Mat, ∑ j, (Matrix.trace (E j*C) / (Fintype.card T : ℂ)) • G j = C)
    (he : ∀ C : Mat, ∑ j, (Matrix.trace (C*G j) / (Fintype.card T : ℂ)) • E j = C)
    (hr : ∀ j, ∃ D, L (P.inclusion D) = rotation i (E j) (G j))
    (horbit : ∀ k : R.K, let e := matrixAdjoint R L k
                         e (pairAxis T i) = pairAxis T i →
                         (∀ j, j ≠ i.castSucc → j ≠ i.succ → e (axis T j) = axis T j) →
                         Supported i (e (direction T i)) ∧
                         let Y := compress i (e (direction T i))
                         Y.toBlocks₁₁ = height Y • (1 : Mat) ∧
                         Y.toBlocks₂₂ = -height Y • (1 : Mat) ∧ Y * Y = 1 ∧
                         ∀ j, Matrix.trace (Y.toBlocks₁₂ * G j) =
                           Matrix.trace (E j * Y.toBlocks₂₁))
    (τ : CompactType A) (b : (Fin τ.dim → ℂ) →ₗ[ℂ] (I → ℂ))
    (Y : (Fin τ.dim → ℂ) → l)
    (hY : ∀ k w, R.pair.adjoint k (Y w) = Y (R.action τ.action k w))
    (hb : ∀ w, b w = blockCharacter L (Y w))
    (hν : Antitone ν) (hi : Falls σ i)
    (hF : ∀ (U : upperBlocks L) v, F.value (X.lieAction U.val v) =
      normalizedExponent (Fintype.card ι) ν (exchange σ i) (blockCharacter L U.val) * F.value v) :
    HasBlockFunctional F τ b i (upperBlocks L)
      (fun Z ↦ normalizedExponent (Fintype.card ι) ν σ (blockCharacter L Z.val)) := by
  let H := activeProjections L i
  let U := activeCoordinate P L i
  let r := activeRestriction P L i
  have hU : AlgebraicPointsSeparate U :=
    CompactRealization.quotient_points r (activeRestriction_surjective _ _ _)
  let g := fun p : U →ₐ[ℂ] ℂ ↦ inducedCompactMap r R (toConv p)
  have hfixed (p) := (mergedAxes_fixed i (matrixAdjoint R L (g p))).mp
    ((active_points R L i (g p)).mp ⟨toConv p,rfl⟩)
  have hone (p) := one_fixed (matrixAdjoint R L (g p)) i (hfixed p).1 (hfixed p).2
  have ho (p) := horbit (g p) (hfixed p).1 (hfixed p).2
  choose D hD using fun j ↦ active_rotation (R := R) L i (E j) (G j) (hr j)
  obtain ⟨Λ, h₁, hΛ, hR⟩ := CompactRealization.simultaneous_integral
    H Γ K hΓ (activeProjections_real Γ L i haxis)
  have ha (p) : PreservesComplement R τ b i (g p) := by
    intro j hj hj' w
    have h := fixed_diagonal (matrixAdjoint R L (g p)) (hone p) j
      ((hfixed p).2 j hj hj') (L (Y w))
    rw [matrixAdjoint_image, hY] at h
    rw [hb,hb]
    exact h
  refine F.active_integral hU r g (inducedCompactMap_eval r R) L ν σ i E G D
    ?_ ?_ hinv hinv' hf he hone (fun p ↦ (hfixed p).1) (fun p ↦ (hfixed p).2)
    (fun p ↦ (ho p).1) (fun p ↦ (ho p).2)
    Λ h₁ hΛ hR ?_ ?_ τ b ha hν hi hF
  · intro j
    rw [hD]
    exact rotation_supported _ _ _
  · intro j
    rw [hD]
    exact rotation_compress _ _ _
  · intro m hm'
    exact (matrixAdjoint_fixed R L m _).mp (direction_fixed i _ (hm m hm'))
  · intro m hm'
    exact (active_points R L i m).mpr (mergedAxes_of_axes i _ (hm m hm'))

end CompactInduction
end SectionNine
end ClassicalFPP
