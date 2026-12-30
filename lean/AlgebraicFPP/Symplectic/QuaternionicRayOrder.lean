import ClassicalFPP.SectionFiveQuaternionicDeformationParameters
import ClassicalFPP.SplitCompactCentralizer

/-! The weak ordering of the signed exponents is constant on the deformation ray. -/
noncomputable section
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 750000
set_option maxRecDepth 3200

namespace ClassicalFPP.SectionFive.QuaternionicDeformationParameters

variable {s m : ℕ} {lam : Fin s → ℕ} (F : QuaternionicDeformationParameters s m lam)
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "v₀" => (⟨0, by simp⟩ : Ray)

theorem ray_order (t : Ray) (i j : Fin s) :
    F.exponentsAt t.val i ≤ F.exponentsAt t.val j ↔
      F.exponentsAt 0 i ≤ F.exponentsAt 0 j := by
  by_cases hi : i ∈ F.moving <;> by_cases hj : j ∈ F.moving
  · rw [F.exponentsAt_moving t.val hi, F.exponentsAt_moving t.val hj,
      F.exponentsAt_moving 0 hi, F.exponentsAt_moving 0 hj]
    constructor <;> intro h <;> linarith
  · exact iff_of_false
      (not_le_of_gt (F.moving_above_fixed t.property hi hj))
      (not_le_of_gt (F.moving_above_fixed (v := 0) le_rfl hi hj))
  · exact iff_of_true
      (le_of_lt (F.moving_above_fixed t.property hj hi))
      (le_of_lt (F.moving_above_fixed (v := 0) le_rfl hj hi))
  · rw [F.exponentsAt_fixed t.val hi, F.exponentsAt_fixed t.val hj,
      F.exponentsAt_fixed 0 hi, F.exponentsAt_fixed 0 hj]

theorem ray_zero (t : Ray) (i : Fin s) :
    F.exponentsAt t.val i = 0 ↔ F.exponentsAt 0 i = 0 := by
  by_cases hi : i ∈ F.moving
  · have hpos : 0 < F.exponents i :=
      lt_of_le_of_lt F.cutoff_nonnegative (F.moving_gt_cutoff hi)
    rw [F.exponentsAt_moving t.val hi, F.exponentsAt_moving 0 hi]
    exact iff_of_false (ne_of_gt (add_pos_of_pos_of_nonneg hpos t.property))
      (ne_of_gt (add_pos_of_pos_of_nonneg hpos le_rfl))
  · rw [F.exponentsAt_fixed t.val hi, F.exponentsAt_fixed 0 hi]

def extendedValues (v : ℝ) : Option (Fin s) → ℝ
  | none => 0
  | some i => F.exponentsAt v i

theorem signed_ray_order (t : Ray) (i j : Option (Fin s) ⊕ Option (Fin s)) :
    OrdinaryInduction.splitDiagonalWeights (R := ℝ) (F.extendedValues t.val) i ≤
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) (F.extendedValues t.val) j ↔
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) (F.extendedValues 0) i ≤
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) (F.extendedValues 0) j := by
  let rayBase := F.extendedValues
  have hRayBaseNonnegative (t : Ray) (i : Option (Fin s)) : 0 ≤ rayBase t.val i := by
    cases i with
    | none => exact le_rfl
    | some i => exact F.exponentsAt_nonnegative t.property i
  have hRayBaseZero (t : Ray) (i : Option (Fin s)) : rayBase t.val i = 0 ↔ rayBase 0 i = 0 := by
    cases i with
    | none => rfl
    | some i => exact F.ray_zero t i
  have hRayBaseOrder (t : Ray) (i j : Option (Fin s)) :
      rayBase t.val i ≤ rayBase t.val j ↔ rayBase 0 i ≤ rayBase 0 j := by
    cases i with
    | none =>
      exact iff_of_true (hRayBaseNonnegative t j) (hRayBaseNonnegative v₀ j)
    | some i =>
      cases j with
      | none =>
        constructor
        · intro h
          have hz : rayBase t.val (some i) = 0 :=
            le_antisymm h (hRayBaseNonnegative t (some i))
          exact le_of_eq ((hRayBaseZero t (some i)).mp hz)
        · intro h
          have hz : rayBase 0 (some i) = 0 :=
            le_antisymm h (hRayBaseNonnegative v₀ (some i))
          exact le_of_eq ((hRayBaseZero t (some i)).mpr hz)
      | some j => exact F.ray_order t i j
  have hNonnegativeOpposite {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
      u ≤ -v ↔ u = 0 ∧ v = 0 := by
    constructor
    · intro h
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨rfl, rfl⟩
      norm_num
  rcases i with i | i <;> rcases j with j | j
  · exact hRayBaseOrder t i j
  · change rayBase t.val i ≤ -rayBase t.val j ↔ rayBase 0 i ≤ -rayBase 0 j
    rw [hNonnegativeOpposite (hRayBaseNonnegative t i) (hRayBaseNonnegative t j),
      hNonnegativeOpposite (hRayBaseNonnegative v₀ i) (hRayBaseNonnegative v₀ j),
      hRayBaseZero, hRayBaseZero]
  · change -rayBase t.val i ≤ rayBase t.val j ↔ -rayBase 0 i ≤ rayBase 0 j
    exact iff_of_true (by linarith [hRayBaseNonnegative t i, hRayBaseNonnegative t j])
      (by linarith [hRayBaseNonnegative v₀ i, hRayBaseNonnegative v₀ j])
  · simpa only [OrdinaryInduction.splitDiagonalWeights, Algebra.algebraMap_self, RingHom.id_apply, Sum.elim_inr, neg_le_neg_iff]
      using hRayBaseOrder t j i

end ClassicalFPP.SectionFive.QuaternionicDeformationParameters
