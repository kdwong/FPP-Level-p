import ClassicalFPP.BlockDiagonalTrace
import ClassicalFPP.MatrixSupportTrace
import AlgebraicFPP.SphericalShift
import Mathlib.Tactic.FieldSimp

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 540000
namespace ClassicalFPP.SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {T L : Type*}
  [Fintype T] [DecidableEq T] [Nonempty T]
  [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

local notation "I" => Fin (n+1)
local notation "J" => Fin (n+1) × T

/-- The normalized trace on each diagonal block. For a quaternionic
matrix the complex block has size two. -/
def blockAverage (Z : Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ) (i : I) : ℂ :=
  (∑ a : T, Z (i,a) (i,a)) / (Fintype.card T : ℂ)

/-- The root multiplicity is the square of the size of a complex block.
In particular the coefficients are $1$ for the split case and $4$ for
the quaternionic case. -/
theorem trace_ad_blockUpper
    (φ : L →ₗ⁅ℂ⁆ Matrix (J) (J) ℂ) (hφ : Function.Injective φ)
    (hs : ∀ Z (i j : I × T), j.1 < i.1 → φ Z i j = 0)
    (hu : ∀ i j : I × T, i.1 ≤ j.1 → ∃ Z, φ Z = Matrix.single i j 1)
    (Z : L) :
    LinearMap.trace ℂ L (LieAlgebra.ad ℂ L Z) = ∑ j : I,
      (((Fintype.card T : ℝ)^2 * (n - 2 * (j.val : ℝ)) : ℝ) : ℂ) * blockAverage (φ Z) j := by
  rw [trace_ad_of_matrix_support φ hφ (fun i j ↦ i.1 ≤ j.1)
    (fun y i j h ↦ hs y i j (lt_of_not_ge h)) hu Z]
  rw [sum_block_diagonal_differences (fun i ↦ φ Z i i)]
  apply Finset.sum_congr rfl
  intro j _
  have ht : (Fintype.card T : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [blockAverage,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,
    Complex.ofReal_sub,Complex.ofReal_ofNat]
  field_simp
  <;> ring

/-- The two opposite normalized inducing characters add up to the
adjoint trace on the full inducing parabolic. -/
theorem normalizedExponent_trace
    (φ : L →ₗ⁅ℂ⁆ Matrix (J) (J) ℂ) (hφ : Function.Injective φ)
    (hs : ∀ Z (i j : I × T), j.1 < i.1 → φ Z i j = 0)
    (hu : ∀ i j : I × T, i.1 ≤ j.1 → ∃ Z, φ Z = Matrix.single i j 1)
    {ν : I → ℝ} (hν : ∀ j, ν (Fin.rev j) = -ν j)
    {d : ℝ} (hd : d = (Fintype.card T : ℝ)^2)
    (Z : L) :
    normalizedExponent d ν Fin.revPerm (blockAverage (φ Z)) +
        normalizedExponent d ν (Equiv.refl _) (blockAverage (φ Z)) =
      LinearMap.trace ℂ L (LieAlgebra.ad ℂ L Z) := by
  rw [normalizedExponent_opposite d hν,hd,trace_ad_blockUpper φ hφ hs hu]

end ClassicalFPP.SectionNine
