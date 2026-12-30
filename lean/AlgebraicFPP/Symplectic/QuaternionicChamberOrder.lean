import Mathlib.Data.Fin.Tuple.Sort
import ClassicalFPP.SectionFiveQuaternionicKnappSteinInput

/-! Ordering the split exponents, with repetitions and zero entries allowed. -/
noncomputable section
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 2600

namespace ClassicalFPP.SectionFive
variable {s : ℕ} (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i)

include hx in
theorem exists_nonnegative_chamber :
    ∃ a : QuaternionicOrdinaryChamber s, (∀ i, a.2 i = 1) ∧
      (∀ i, 0 ≤ quaternionicChamberExponents a x i) ∧ Monotone (quaternionicChamberExponents a x) := by
  let p := Tuple.sort x
  refine ⟨(p.symm, fun _ ↦ 1),fun _ ↦ rfl,fun i ↦ ?_,fun i j hij ↦ ?_⟩
  · simpa [quaternionicChamberExponents] using hx (p i)
  have h : x (p i) ≤ x (p j) := Tuple.monotone_sort x hij
  simpa [quaternionicChamberExponents] using h

include hx in
theorem chamber_root_order (positiveChamber : QuaternionicOrdinaryChamber s)
    (hPositiveSigns : ∀ i, positiveChamber.2 i = 1)
    (hPositiveChamber : Monotone (quaternionicChamberExponents positiveChamber x))
    (i j : Fin s ⊕ Fin s)
    (hij : OrdinaryInduction.splitDiagonalWeights (R := ℝ)
      (quaternionicChamberGrading positiveChamber) i <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (quaternionicChamberGrading positiveChamber) j) :
    OrdinaryInduction.splitDiagonalWeights (R := ℝ) x i ≤
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) x j := by
  have hPositiveGrading (i : Fin s) : quaternionicChamberGrading positiveChamber i =
      ((positiveChamber.1 i).val : ℝ) + 1 := by
    simp [quaternionicChamberGrading, hPositiveSigns]
  have hPositiveExponent (i : Fin s) :
      quaternionicChamberExponents positiveChamber (x)
        (positiveChamber.1 i) = x i := by
    simp [quaternionicChamberExponents, hPositiveSigns]
  have hPositiveOrdered (i j : Fin s)
      (hij : quaternionicChamberGrading positiveChamber i <
        quaternionicChamberGrading positiveChamber j) :
      x i ≤ x j := by
    rw [hPositiveGrading, hPositiveGrading] at hij
    have hval : ((positiveChamber.1 i).val : ℝ) ≤ ((positiveChamber.1 j).val : ℝ) := by linarith
    have hnat : (positiveChamber.1 i).val ≤ (positiveChamber.1 j).val := by exact_mod_cast hval
    have h := hPositiveChamber (show positiveChamber.1 i ≤ positiveChamber.1 j from hnat)
    rwa [hPositiveExponent, hPositiveExponent] at h
  rcases i with i | i <;> rcases j with j | j
  all_goals
    simp only [OrdinaryInduction.splitDiagonalWeights, Algebra.algebraMap_self, RingHom.id_apply, Sum.elim_inl, Sum.elim_inr] at hij ⊢
  · exact hPositiveOrdered i j hij
  · rw [hPositiveGrading, hPositiveGrading] at hij
    have hi : (0 : ℝ) ≤ (positiveChamber.1 i).val := Nat.cast_nonneg _
    have hj : (0 : ℝ) ≤ (positiveChamber.1 j).val := Nat.cast_nonneg _
    linarith
  · exact (neg_nonpos.mpr (hx i)).trans
      (hx j)
  · exact neg_le_neg (hPositiveOrdered j i (neg_lt_neg_iff.mp hij))

theorem opposite_diagonal (a : QuaternionicOrdinaryChamber s) (u : Fin s ⊕ Fin s) :
    OrdinaryInduction.splitDiagonalWeights (R := ℝ)
      (quaternionicChamberGrading (quaternionicOppositeChamber s a)) u =
      -OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading a) u := by
  have h : quaternionicChamberGrading (quaternionicOppositeChamber s a) =
      -quaternionicChamberGrading a := by
    funext i
    simp [quaternionicOppositeChamber, quaternionicChamberGrading,
      Units.val_neg, Int.cast_neg, neg_mul]
  rw [h]
  cases u <;> simp [OrdinaryInduction.splitDiagonalWeights]

end ClassicalFPP.SectionFive
