import AlgebraicFPP.SphericalBlockTrace
import AlgebraicFPP.SphericalMatrixSigns

noncomputable section
open scoped Classical TensorProduct
open Langlands.RealCoveringGroups Langlands.HarishChandra WithConv
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine.CompactInduction
open ActiveBlock LieAlgebra ABPTV RationalComodule

attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]
local notation "I" => Fin (n+1)
local notation "J" => Fin (n+1) × T
local notation "Small" => Matrix T T ℂ
local notation "PairMat" => Matrix (T ⊕ T) (T ⊕ T) ℂ
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ


variable {l : Type} [LieRing l] [LieAlgebra ℂ l]
    (L : l ≃ₗ⁅ℂ⁆ (Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ))

variable [FiniteDimensional ℂ l] [Nonempty T]

local notation "σ₀" => Equiv.refl (Fin (n+1))
local notation "d" => (Fintype.card T : ℝ)^2

/-- The two normalized exponents at opposite real parameters sum to the
modular character of the block upper triangular parabolic. -/
theorem upper_opposite_trace (ν : I → ℝ) (U : upperBlocks L) :
    normalizedExponent (d) (-ν) σ₀ (blockCharacter L U.val) +
      normalizedExponent (d) ν σ₀ (blockCharacter L U.val) =
        LinearMap.trace ℂ (upperBlocks L) (LieAlgebra.ad ℂ (upperBlocks L) U) := by
  let q := upperBlocks L
  let φ : q →ₗ⁅ℂ⁆ (Full) := L.toLieHom.comp q.incl
  have hφ : Function.Injective φ := fun _ _ h ↦ Subtype.ext (L.injective h)
  have hs : ∀ Z (i j : I × T), j.1 < i.1 → φ Z i j = 0 :=
    fun Z a b h ↦ Z.property a b (not_le_of_gt h)
  have hu : ∀ i j : I × T, i.1 ≤ j.1 → ∃ Z, φ Z = Matrix.single i j 1 := by
    intro x y h
    let W := Matrix.single x y (1 : ℂ)
    have hW : L.symm W ∈ q := by
      change L (L.symm W) ∈ triangular n T
      rw [L.apply_symm_apply]
      exact triangular_single x y h
    exact ⟨⟨L.symm W,hW⟩,L.apply_symm_apply W⟩
  rw [trace_ad_blockUpper φ hφ hs hu]
  unfold normalizedExponent
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change ((-ν j + (d) * ((n : ℝ)/2 - j.val) : ℝ) : ℂ) * blockCharacter L U.val j +
      ((ν j + (d) * ((n : ℝ)/2 - j.val) : ℝ) : ℂ) * blockCharacter L U.val j =
      (((d) * (n - 2 * (j.val : ℝ)) : ℝ) : ℂ) * blockCharacter L U.val j
  rw [← add_mul,← Complex.ofReal_add]
  congr 2
  ring

end ClassicalFPP.SectionNine.CompactInduction
