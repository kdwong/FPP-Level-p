import ClassicalFPP.SphericalActiveScalarDiagonal
import ClassicalFPP.SphericalActiveParabolic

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


theorem scalarBlocks_sum (z : I → ℂ) :
    scalarBlocks T z = ∑ j : I, z j • axis T j := by
  ext a b
  rw [Matrix.sum_apply]
  by_cases hab : a = b
  · subst b
    simp [scalarBlocks,axis,smul_eq_mul]
  · simp [scalarBlocks,axis,Matrix.diagonal_apply,hab]

theorem scalarBlocks_bracket (z : I → ℂ) (X : Full) (a b : J) :
    ⁅scalarBlocks T z,X⁆ a b = (z a.1 - z b.1) * X a b := by
  rw [Ring.lie_def,scalarBlocks,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
  ring

theorem scalarBlocks_single (z : I → ℂ) (a b : J) (w : ℂ) :
    ⁅scalarBlocks T z,Matrix.single a b w⁆ =
      (z a.1 - z b.1) • Matrix.single a b w := by
  ext c d
  rw [scalarBlocks_bracket,Matrix.smul_apply,smul_eq_mul]
  by_cases ha : a = c
  · subst c
    by_cases hb : b = d
    · subst d; rfl
    · simp [Matrix.single_apply,hb]
  · simp [Matrix.single_apply,ha]

/-- A Lie algebra automorphism fixing all individual projections preserves
the parabolic of the ordered decomposition. -/
theorem triangular_stable (e : (Full) ≃ₗ⁅ℂ⁆ (Full))
    (h : ∀ j, e (axis T j) = axis T j)
    (Y : Full) (hY : Y ∈ triangular n T) : e Y ∈ triangular n T := by
  let z : I → ℂ := fun j ↦ j.val
  have hz : e (scalarBlocks T z) = scalarBlocks T z := by
    rw [scalarBlocks_sum,map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul,h]
  rw [Matrix.matrix_eq_sum_single Y,map_sum]
  apply (triangular n T).toSubmodule.sum_mem
  intro a _
  rw [map_sum]
  apply (triangular n T).toSubmodule.sum_mem
  intro b _
  by_cases hab : a.1 ≤ b.1
  · intro c d hcd
    have hx := congrArg e (scalarBlocks_single z a b (Y a b))
    rw [e.map_lie,hz,map_smul] at hx
    have hy := congrArg (fun X : Full ↦ X c d) hx
    rw [scalarBlocks_bracket,Matrix.smul_apply,smul_eq_mul] at hy
    by_contra hn
    have hd := mul_right_cancel₀ hn hy
    rw [sub_eq_sub_iff_add_eq_add] at hd
    have he : c.1.val + b.1.val = a.1.val + d.1.val := by
      dsimp [z] at hd
      exact_mod_cast hd
    exact hcd (by omega)
  · rw [hY _ _ hab,Matrix.single_zero,map_zero]
    exact Submodule.zero_mem _
end ClassicalFPP.SectionNine.ActiveBlock
