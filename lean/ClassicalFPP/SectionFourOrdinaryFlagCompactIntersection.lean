import ClassicalFPP.SectionFourMovingBlockParabolicGroup
import ClassicalFPP.MatrixDiagonalCentralizerSupport

/-! The compact intersection with the real symplectic flag parabolic
in the mixed coordinates of the central datum. -/

noncomputable section

open Matrix Langlands.RealCoveringGroups

set_option autoImplicit false
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

variable {n s : ℕ} (hs : 2 * s ≤ n)

local notation "Sp" => Matrix.symplecticGroup (Fin n) ℝ
local notation "K" => symplecticOrthogonalSubgroup (Fin n)
local notation "C" => centralRealCartanChange s hs

/-- A real compact point belongs to the chosen flag parabolic precisely
when its matrix in the mixed frame commutes with the split diagonal. -/
theorem centralRealSplitFlagParabolic_compact_iff
    (x : Fin n → ℝ) (g : K) :
    g.val ∈ centralRealSplitFlagParabolic hs x ↔
      Commute (((C)⁻¹).val * g.val.val * (C).val)
        (Matrix.diagonal (OrdinaryInduction.splitDiagonalWeights (R := ℝ) x)) := by
  let c : K := ⟨C, (Matrix.mem_orthogonalGroup_iff' _ _).mpr (centralRealCartanChange_orthogonal s hs)⟩
  let a : K := c⁻¹ * g * c
  let X := a.val.val
  let w := OrdinaryInduction.splitDiagonalWeights (R := ℝ) x
  rw [centralRealSplitFlagParabolic_mem]
  change X.BlockTriangular (fun i ↦ -w i) ↔ Commute X (Matrix.diagonal w)
  rw [show Commute X (Matrix.diagonal w) ↔ ∀ i j, w i ≠ w j → X i j = 0 from by
    simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
      commute_realDiagonal_iff_support w X]
  constructor
  · intro h i j hij
    let u := ((Matrix.symplecticGroup (Fin n) ℝ).subtype.toHomUnits) a.val
    let _ : Invertible X := u.invertible
    have hi := Matrix.blockTriangular_inv_of_blockTriangular h
    have horth : X.transpose * X = 1 :=
      (Matrix.mem_orthogonalGroup_iff' _ _).mp a.property
    rw [Matrix.inv_eq_left_inv horth] at hi
    rcases lt_or_gt_of_ne hij with hij | hij
    · exact h (i := i) (j := j) (neg_lt_neg hij)
    · exact hi (i := j) (j := i) (neg_lt_neg hij)
  · intro h i j hij
    exact h i j (ne_of_lt (neg_lt_neg_iff.mp hij))

/-- Signed eigenspace reordering preserves the compact intersection
of a real symplectic flag parabolic. -/
theorem centralRealSplitFlagParabolic_compact_iff_of_same_signed_eigenspaces
    (x y : Fin n → ℝ)
    (hxy : ∀ i j : Fin n ⊕ Fin n,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) x i =
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) x j ↔
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) y i =
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) y j)
    (g : K) :
    g.val ∈ centralRealSplitFlagParabolic hs x ↔ g.val ∈ centralRealSplitFlagParabolic hs y := by
  let A := ((C)⁻¹).val * g.val.val * (C).val
  let u := OrdinaryInduction.splitDiagonalWeights (R := ℝ) x
  let v := OrdinaryInduction.splitDiagonalWeights (R := ℝ) y
  rw [centralRealSplitFlagParabolic_compact_iff, centralRealSplitFlagParabolic_compact_iff]
  change Commute A (Matrix.diagonal u) ↔ Commute A (Matrix.diagonal v)
  have hsupp (w : Fin n ⊕ Fin n → ℝ) :
      Commute A (Matrix.diagonal w) ↔ ∀ i j, w i ≠ w j → A i j = 0 := by
    simpa only [Algebra.algebraMap_self, RingHom.id_apply] using commute_realDiagonal_iff_support w A
  rw [hsupp, hsupp]
  exact ⟨fun h i j hij ↦ h i j ((hxy i j).not.mpr hij),
    fun h i j hij ↦ h i j ((hxy i j).not.mp hij)⟩

end ClassicalFPP.SectionFour
