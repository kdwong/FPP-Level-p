import ClassicalFPP.SphericalActiveCoarseGrading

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


private theorem single_mem_adjacent (i : Fin n)
    (e : (Full) ≃ₗ⁅ℂ⁆ (Full)) (h : e (coarse T i) = coarse T i)
    (a b : J) (hab : permissible i a.1 b.1) (z : ℂ) :
    e (Matrix.single a b z) ∈ adjacent T i := by
  intro c d hcd
  have hx := congrArg e (coarse_single i a b z)
  rw [e.map_lie,h,map_smul] at hx
  have hy := congrArg (fun X : Full ↦ X c d) hx
  rw [coarse_bracket,Matrix.smul_apply,smul_eq_mul] at hy
  by_contra hn
  have hd := mul_right_cancel₀ hn hy
  rw [sub_eq_sub_iff_add_eq_add] at hd
  have he : merged i c.1 + merged i b.1 = merged i a.1 + merged i d.1 := by
    exact_mod_cast hd
  exact hcd ((merged_le i _ _).mp (by have := (merged_le i _ _).mpr hab; omega))

/-- The stabilizer of the coarser grading preserves its parabolic. -/
theorem adjacent_stable (i : Fin n) (e : (Full) ≃ₗ⁅ℂ⁆ (Full))
    (h : e (coarse T i) = coarse T i) (Y : Full) (hY : Y ∈ adjacent T i) :
    e Y ∈ adjacent T i := by
  rw [Matrix.matrix_eq_sum_single Y,map_sum]
  apply (adjacent T i).toSubmodule.sum_mem
  intro a _
  rw [map_sum]
  apply (adjacent T i).toSubmodule.sum_mem
  intro b _
  by_cases h₀ : permissible i a.1 b.1
  · exact single_mem_adjacent i e h a b h₀ _
  · rw [hY _ _ h₀,Matrix.single_zero,map_zero]
    exact Submodule.zero_mem _

/-- Stabilizing the adjacent pair and the spectator axes suffices. -/
theorem triangular_image (i : Fin n) (e : (Full) ≃ₗ⁅ℂ⁆ (Full))
    (hp : e (pairAxis T i) = pairAxis T i)
    (h : ∀ j, j ≠ i.castSucc → j ≠ i.succ → e (axis T j) = axis T j)
    (Y : Full) (hY : Y ∈ triangular n T) : e Y ∈ adjacent T i :=
  adjacent_stable i e (coarse_fixed e i hp h) _ (triangular_le_adjacent i hY)

end ClassicalFPP.SectionNine.ActiveBlock
