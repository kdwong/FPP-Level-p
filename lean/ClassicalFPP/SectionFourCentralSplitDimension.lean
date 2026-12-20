import ClassicalFPP.SectionFourCentralSplitSpace

/-! The number of independent real split directions of the central datum. -/

noncomputable section
open Matrix LieAlgebra
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

/-- Choose the first axis of every mirrored pair and each unpaired axis. -/
def centralSplitAxis (i : Fin n) : Fin (n - s) :=
  if h : i.val < n - s then ⟨i.val, h⟩
  else ⟨i.rev.val, by simp only [Fin.val_rev]; omega⟩

theorem centralSplitAxis_paired (i : Fin n) :
    centralSplitAxis s hs (centralPairedAxes s hs i) = centralSplitAxis s hs i := by
  rw [centralPairedAxes_apply]
  have hi := i.isLt
  by_cases hl : i.val < s
  · rw [if_pos (Or.inl hl)]
    have hf : i.val < n - s := by omega
    have hr : ¬i.rev.val < n - s := by simp only [Fin.val_rev]; omega
    simp only [centralSplitAxis, dif_neg hr, dif_pos hf, Fin.rev_rev]
  · by_cases hu : n - s ≤ i.val
    · rw [if_pos (Or.inr hu)]
      have hr : i.rev.val < n - s := by simp only [Fin.val_rev]; omega
      simp only [centralSplitAxis, dif_pos hr, dif_neg (not_lt_of_ge hu)]
    · rw [if_neg (not_or.mpr ⟨hl, hu⟩)]

/-- Restriction to the first n-s axes is a linear equivalence on the
functions constant on each paired set. -/
def centralSplitFunctionEquiv : centralSplitFunctions s hs ≃ₗ[ℝ] (Fin (n - s) → ℝ) where
  toFun d i := d.val ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n s)⟩
  invFun v := ⟨fun i ↦ v (centralSplitAxis s hs i),
    fun i ↦ congrArg v (centralSplitAxis_paired s hs i)⟩
  left_inv d := by
    apply Subtype.ext
    funext i
    change d.val ⟨(centralSplitAxis s hs i).val, _⟩ = d.val i
    by_cases hi : i.val < n - s
    · simp only [centralSplitAxis, dif_pos hi]
    · have hp : i.val < s ∨ n - s ≤ i.val := Or.inr (by omega)
      have he := d.property i
      rw [centralPairedAxes_apply, if_pos hp] at he
      simpa only [centralSplitAxis, dif_neg hi] using he
  right_inv v := by
    funext i
    simp only [centralSplitAxis, dif_pos i.isLt]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem centralSplitFunctions_finrank : Module.finrank ℝ (centralSplitFunctions s hs) = n - s := by
  calc
    _ = Module.finrank ℝ (Fin (n - s) → ℝ) :=
      (centralSplitFunctionEquiv s hs).finrank_eq
    _ = n - s := by simp

theorem centralRealSplitAlgebra_finrank :
    Module.finrank ℝ (centralRealSplitAlgebra s hs) = n - s := by
  change Module.finrank ℝ (LinearMap.range (centralRealSplitLinear s hs)) = n - s
  rw [← (LinearEquiv.ofInjective (centralRealSplitLinear s hs)
    (centralRealSplitLinear_injective s hs)).finrank_eq]
  exact centralSplitFunctions_finrank s hs

/-- For n=2s+j+b, the constructed abelian real split subalgebra has
dimension s+j+b, as required by the central ordinary inducing Cartan. -/
theorem central_normal_split_dimension {j b : ℕ} (hlen : 2 * s + j + b = n) :
    Module.finrank ℝ (centralRealSplitAlgebra s hs) = s + j + b := by
  rw [centralRealSplitAlgebra_finrank]
  omega

end ClassicalFPP.SectionFour
