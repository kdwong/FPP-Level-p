import ClassicalFPP.SphericalActiveScalarDiagonal
import ClassicalFPP.SphericalActiveDiagonalBlocks

noncomputable section
open scoped Classical
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 560000
namespace ClassicalFPP.SectionNine.ActiveBlock

attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]
local notation "I" => Fin (n+1)
local notation "J" => Fin (n+1) × T
local notation "Small" => Matrix T T ℂ
local notation "PairMat" => Matrix (T ⊕ T) (T ⊕ T) ℂ
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ

/-- Scalar endomorphisms on each of the given summands. -/
def scalarSection : (I → ℂ) →ₗ[ℂ] Full where
  toFun := scalarBlocks T
  map_add' x y := by
    ext a b
    by_cases h : a = b <;> simp [scalarBlocks,Matrix.diagonal_apply,h]
  map_smul' c x := by
    ext a b
    by_cases h : a = b <;> simp [scalarBlocks,Matrix.diagonal_apply,h]

theorem scalarSection_apply (x : I → ℂ) :
    scalarSection (T := T) x = scalarBlocks T x := rfl

theorem scalarSection_eq (x : I → ℂ) :
    scalarSection (T := T) x = ∑ i, x i • axis T i := by
  ext a b
  rw [Matrix.sum_apply,scalarSection_apply]
  by_cases h : a = b
  · subst b
    simp [scalarBlocks,axis]
  · simp [scalarBlocks,axis,Matrix.diagonal_apply,h]

theorem scalarBlocks_pow (x : I → ℂ) (d : ℕ) :
    (scalarBlocks T x) ^ d = scalarBlocks T (fun i ↦ x i ^ d) := by
  unfold scalarBlocks
  rw [Matrix.diagonal_pow]
  rfl

end ClassicalFPP.SectionNine.ActiveBlock
