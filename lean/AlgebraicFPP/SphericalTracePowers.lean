import AlgebraicFPP.SphericalSymmetricRestriction
import AlgebraicFPP.InvariantTracePower

noncomputable section
open scoped Classical
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 560000
namespace ClassicalFPP.SectionNine.CompactInduction
open ActiveBlock LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]
local notation "I" => Fin (n+1)
local notation "J" => Fin (n+1) × T
local notation "Small" => Matrix T T ℂ
local notation "PairMat" => Matrix (T ⊕ T) (T ⊕ T) ℂ
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ


variable {l : Type} [LieRing l] [LieAlgebra ℂ l]
    (L : l ≃ₗ⁅ℂ⁆ (Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ))

open ABPTV
variable {k : Type} [LieRing k] [LieAlgebra ℂ k] (j : k →ₗ⁅ℂ⁆ l)

/-- The defining action of the general linear Lie algebra on all the
summands of the diagonal section. -/
def definingRepresentation : l →ₗ⁅ℂ⁆ Module.End ℂ (J → ℂ) where
  toLinearMap := Matrix.toLinAlgEquiv'.toLinearMap.comp L.toLinearEquiv.toLinearMap
  map_lie' := by
    intro X Y
    change Matrix.toLinAlgEquiv' (L ⁅X,Y⁆) =
      ⁅Matrix.toLinAlgEquiv' (L X),Matrix.toLinAlgEquiv' (L Y)⁆
    rw [L.map_lie,Ring.lie_def,Ring.lie_def,map_sub,map_mul,map_mul]

theorem definingRepresentation_trace (m : ℕ) (x : I → ℂ) :
    LinearMap.trace ℂ (J → ℂ) ((definingRepresentation L (diagonalSection L x)) ^ m) =
      (Fintype.card T : ℂ) * PowerSums.power m x := by
  change LinearMap.trace ℂ (J → ℂ)
    ((Matrix.toLinAlgEquiv' (L (diagonalSection L x))) ^ m) = _
  rw [← map_pow,diagonalSection_value,scalarBlocks_pow]
  change LinearMap.trace ℂ (J → ℂ)
    (Matrix.toLin' (scalarBlocks T fun i ↦ x i ^ m)) = _
  rw [Matrix.trace_toLin'_eq,scalarBlocks_trace]
  rfl

/-- Each power sum on the scalar blocks is the restriction of a trace
power, divided by the dimension of one block. -/
theorem powerSum_restriction [Nonempty T] (m : ℕ) :
    PowerSums.power (ι := I) m ∈ Algebra.adjoin ℂ
      (restrictedInvariants (diagonalSection L) : Set ((I → ℂ) → ℂ)) := by
  have h := trace_power_mem (diagonalSection L) (definingRepresentation L) m
  let A := Algebra.adjoin ℂ (restrictedInvariants (diagonalSection L) : Set ((I → ℂ) → ℂ))
  have ht : (Fintype.card T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have he : (Fintype.card T : ℂ)⁻¹ •
      (fun x ↦ LinearMap.trace ℂ (J → ℂ)
        ((definingRepresentation L (diagonalSection L x)) ^ m)) = PowerSums.power m := by
    funext x
    rw [Pi.smul_apply,smul_eq_mul,definingRepresentation_trace,inv_mul_cancel_left₀ ht]
  exact he ▸ A.smul_mem (Algebra.subset_adjoin h) (Fintype.card T : ℂ)⁻¹

end ClassicalFPP.SectionNine.CompactInduction
