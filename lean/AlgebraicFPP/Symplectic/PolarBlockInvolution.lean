import AlgebraicFPP.Symplectic.PolarRowSign

/-! The automorphism of a general linear block with two compact rows. -/

noncomputable section
open Matrix LieAlgebra
open scoped Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.PolarRestriction

variable {I : Type*} {s : I → Bool}

attribute [local instance 100] LieRing.ofAssociativeRing
variable [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

namespace Frame
variable (D : Frame s) (b : Bool)
local notation "p" => D.mate

/-- When the two rows are interchanged we use the matching of the
whole block. In the other case the permutation is trivial. -/
def permutation : Equiv.Perm I := if b then D.mate else Equiv.refl I

variable [Nonempty I]

def blockEquiv : M ≃ₗ⁅ℂ⁆ M :=
  if b then ((outerTranspose I).trans (Matrix.reindexLieEquiv D.mate)).trans (rowSignEquiv s)
  else outerTranspose I

theorem block_one : D.blockEquiv b 1 = 1 := by
  cases b <;> simp [blockEquiv,outerTranspose_scalar,reindex_one,rowSignEquiv_one]

theorem block_diagonal (i : I) :
    D.blockEquiv b (single i i 1) =
      (2 / (Fintype.card I : ℂ)) • (1 : M) -
        single (D.permutation b i) (D.permutation b i) 1 := by
  cases b <;> simp [blockEquiv,outerTranspose_diagonal,map_sub,map_smul,
    permutation,reindex_one,reindex_unit,rowSignEquiv_one,rowSignEquiv_single]

variable (hb : b = true → ∀ i, D.mate i ≠ i)

include hb in
theorem block_off_diagonal {i j : I} (hij : i ≠ j) (h : s i = s j) :
    D.blockEquiv b (single i j 1) =
      -single (D.permutation b j) (D.permutation b i) 1 := by
  cases b with
  | false => exact outerTranspose_cross hij
  | true =>
    have h₁ := D.cross i (hb rfl i)
    have h₂ := D.cross j (hb rfl j)
    have he : s ((p) j) = s ((p) i) := by
      rw [h] at h₁
      have aux (x y z : Bool) (hy : y ≠ x) (hz : z ≠ x) : y = z := by
        revert hy hz
        cases x <;> cases y <;> cases z <;> decide
      exact aux _ _ _ h₂ h₁
    change rowSignEquiv s (Matrix.reindexLieEquiv D.mate
      (outerTranspose I (single i j 1))) = -single (D.mate j) (D.mate i) 1
    rw [outerTranspose_cross hij, map_neg,reindex_unit,map_neg,rowSignEquiv_single,if_pos he]

/-- Each infinitesimal rotation of a matched pair is fixed, in
both normalizations. -/
theorem block_rotation (i : I) :
    D.blockEquiv b (single i ((p) i) 1 - single ((p) i) i 1) =
      single i ((p) i) 1 - single ((p) i) i 1 := by
  by_cases hi : (p) i = i
  · rw [hi,sub_self,map_zero]
  have hc := D.cross i hi
  have he : outerTranspose I (single i (D.mate i) 1 - single (D.mate i) i 1) =
      single i (D.mate i) 1 - single (D.mate i) i 1 := by
    rw [map_sub, outerTranspose_cross (Ne.symm hi), outerTranspose_cross hi]
    abel
  cases b with
  | false => exact he
  | true =>
    change rowSignEquiv s (Matrix.reindexLieEquiv D.mate
      (outerTranspose I (single i (D.mate i) 1 - single (D.mate i) i 1))) = _
    rw [he,map_sub,reindex_unit,reindex_unit,D.twice,map_sub,
      rowSignEquiv_single,if_neg hc,rowSignEquiv_single,if_neg (Ne.symm hc)]
    abel

end Frame
end ClassicalFPP.PolarRestriction
