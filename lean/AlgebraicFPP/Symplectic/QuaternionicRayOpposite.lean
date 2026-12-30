import AlgebraicFPP.Symplectic.QuaternionicChamberOrder
import Mathlib.Data.Fin.Rev
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.Interval.Finset.Fin
import AlgebraicFPP.Symplectic.QuaternionicRayBlocks
import ClassicalFPP.SectionFiveQuaternionicKnappSteinInput

/-! The positive chamber and the relative opposite for a quaternionic deformation. -/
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

variable (positiveChamber : QuaternionicOrdinaryChamber s)
  (hPositiveSigns : ∀ i, positiveChamber.2 i = 1)
  (hPositiveChamber : ∀ t : Ray, (∀ i, 0 ≤ quaternionicChamberExponents positiveChamber (F.exponentsAt t.val) i) ∧
    Monotone (quaternionicChamberExponents positiveChamber (F.exponentsAt t.val)))

include hPositiveSigns hPositiveChamber in
theorem positive_root_order (t : Ray) (i j : Fin s ⊕ Fin s)
    (hij : OrdinaryInduction.splitDiagonalWeights (R := ℝ)
      (quaternionicChamberGrading positiveChamber) i <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (quaternionicChamberGrading positiveChamber) j) :
    OrdinaryInduction.splitDiagonalWeights (R := ℝ) (F.exponentsAt t.val) i ≤
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) (F.exponentsAt t.val) j := by
  exact chamber_root_order (F.exponentsAt t.val) (F.exponentsAt_nonnegative t.property)
    positiveChamber hPositiveSigns (hPositiveChamber t).2 i j hij

local notation "ζ₀" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
  (fun i : Fin s ↦ if i ∈ F.moving then 1 else 0)

include hPositiveSigns hPositiveChamber in
/-- The intermediate ordering reverses the moving positions.
The first crossing is constant in the deformation parameter and
every subsequent crossing has positive slope. -/
theorem exists_moving_opposite :
    ∃ leviOpposite : QuaternionicOrdinaryChamber s,
    (∀ (p q : Fin s ⊕ Fin s)
    (hpq : OrdinaryInduction.splitDiagonalWeights (R := ℝ)
      (quaternionicChamberGrading leviOpposite) p <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading leviOpposite) q)
    (hqp : OrdinaryInduction.splitDiagonalWeights (R := ℝ)
      (quaternionicChamberGrading (quaternionicOppositeChamber s positiveChamber)) q <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (quaternionicChamberGrading (quaternionicOppositeChamber s positiveChamber)) p),
    (ζ₀) p < (ζ₀) q) ∧
    (∀ (p q : Fin s ⊕ Fin s)
    (hpq : OrdinaryInduction.splitDiagonalWeights (R := ℝ)
      (quaternionicChamberGrading positiveChamber) p <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading positiveChamber) q)
    (hqp : OrdinaryInduction.splitDiagonalWeights (R := ℝ)
      (quaternionicChamberGrading leviOpposite) q <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading leviOpposite) p),
    (ζ₀) p = (ζ₀) q) := by
  have hPositiveGrading (i : Fin s) : quaternionicChamberGrading positiveChamber i =
      ((positiveChamber.1 i).val : ℝ) + 1 := by
    simp [quaternionicChamberGrading, hPositiveSigns]
  have hPositiveExponent (t : Ray) (i : Fin s) :
      quaternionicChamberExponents positiveChamber (F.exponentsAt t.val)
        (positiveChamber.1 i) = F.exponentsAt t.val i := by
    simp [quaternionicChamberExponents, hPositiveSigns]
  have hOppositeGrading (a : QuaternionicOrdinaryChamber s) :
      quaternionicChamberGrading (quaternionicOppositeChamber s a) =
        -quaternionicChamberGrading a := by
    funext i
    simp [quaternionicOppositeChamber, quaternionicChamberGrading,
      Units.val_neg, Int.cast_neg, neg_mul]
  let ζ := OrdinaryInduction.splitDiagonalWeights (R := ℝ)
    (fun i : Fin s ↦ if i ∈ F.moving then 1 else 0)
  have hCentralGradingOrder (d : Fin s → ℝ)
      (hpos : ∀ i ∈ F.moving, 0 < d i)
      (hsep : ∀ i ∈ F.moving, ∀ j ∉ F.moving, |d j| < d i)
      (p q : Fin s ⊕ Fin s)
      (hpq : OrdinaryInduction.splitDiagonalWeights (R := ℝ) d p <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) d q) : ζ p ≤ ζ q := by
    rcases p with i | i <;> rcases q with j | j
    all_goals
      simp only [OrdinaryInduction.splitDiagonalWeights, Algebra.algebraMap_self, RingHom.id_apply, Sum.elim_inl, Sum.elim_inr] at hpq
    all_goals
      by_cases hi : i ∈ F.moving <;> by_cases hj : j ∈ F.moving <;>
        simp [ζ, OrdinaryInduction.splitDiagonalWeights, hi, hj]
    all_goals first
      | have h := hsep i hi j hj
        have hu := le_abs_self (d j)
        have hl := neg_le_abs (d j)
        linarith
      | have h := hsep j hj i hi
        have hu := le_abs_self (d i)
        have hl := neg_le_abs (d i)
        linarith
      | have hi' := hpos i hi
        have hj' := hpos j hj
        linarith
  have hMovingAboveFixedGrade (i j : Fin s) (hi : i ∈ F.moving) (hj : j ∉ F.moving) :
      quaternionicChamberGrading positiveChamber j < quaternionicChamberGrading positiveChamber i := by
    have hPosition : (positiveChamber.1 j).val < (positiveChamber.1 i).val := by
      by_contra hn
      have hnat : (positiveChamber.1 i).val ≤ (positiveChamber.1 j).val := le_of_not_gt hn
      have h := (hPositiveChamber v₀).2
        (show positiveChamber.1 i ≤ positiveChamber.1 j from hnat)
      rw [hPositiveExponent, hPositiveExponent] at h
      exact (not_le_of_gt (F.moving_above_fixed (v := 0) le_rfl hi hj)) h
    rw [hPositiveGrading, hPositiveGrading]
    exact (add_lt_add_iff_right (1 : ℝ)).mpr (Nat.cast_lt.mpr hPosition)
  have hPositiveGradePositive (i : Fin s) : 0 < quaternionicChamberGrading positiveChamber i := by
    rw [hPositiveGrading]
    positivity
  have hPositiveGradeSeparated (i : Fin s) (hi : i ∈ F.moving)
      (j : Fin s) (hj : j ∉ F.moving) :
      |quaternionicChamberGrading positiveChamber j| < quaternionicChamberGrading positiveChamber i := by
    rw [abs_of_pos (hPositiveGradePositive j)]
    exact hMovingAboveFixedGrade i j hi hj
  let movingPositions : Finset (Fin s) := F.moving.image positiveChamber.1
  let positionOrder : Fin movingPositions.card ≃o movingPositions :=
    movingPositions.orderIsoOfFin rfl
  let movingPositionReversal : Equiv.Perm movingPositions :=
    positionOrder.toEquiv.symm.trans (Fin.revPerm.trans positionOrder.toEquiv)
  let reversePositions : Equiv.Perm (Fin s) :=
    Equiv.Perm.ofSubtype movingPositionReversal
  have hPositionMember (i : Fin s) : positiveChamber.1 i ∈ movingPositions ↔ i ∈ F.moving := by
    constructor
    · intro h
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp h
      exact positiveChamber.1.injective hji ▸ hj
    · intro hi
      exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
  have hReverseMember (k : Fin s) : reversePositions k ∈ movingPositions ↔ k ∈ movingPositions :=
    Equiv.Perm.ofSubtype_apply_mem_iff_mem movingPositionReversal k
  have hReverseFixed (k : Fin s) (hk : k ∉ movingPositions) : reversePositions k = k :=
    Equiv.Perm.ofSubtype_apply_of_not_mem movingPositionReversal hk
  have hReverseOrder (i j : movingPositions) (hij : i < j) :
      reversePositions j.val < reversePositions i.val := by
    rw [show reversePositions j.val = (movingPositionReversal j).val from
      Equiv.Perm.ofSubtype_apply_coe movingPositionReversal j,
      show reversePositions i.val = (movingPositionReversal i).val from
      Equiv.Perm.ofSubtype_apply_coe movingPositionReversal i]
    change positionOrder (positionOrder.symm j).rev < positionOrder (positionOrder.symm i).rev
    exact positionOrder.strictMono (Fin.rev_lt_rev.mpr (positionOrder.symm.strictMono hij))
  let movingReindex (i : Fin s) : Fin s := positiveChamber.1.symm (reversePositions (positiveChamber.1 i))
  have hMovingReindexMember (i : Fin s) : movingReindex i ∈ F.moving ↔ i ∈ F.moving := by
    rw [← hPositionMember (movingReindex i)]
    simpa only [movingReindex, Equiv.apply_symm_apply] using
      (hReverseMember (positiveChamber.1 i)).trans (hPositionMember i)
  let leviOpposite : QuaternionicOrdinaryChamber s :=
    (positiveChamber.1.trans reversePositions, fun k ↦ if k ∈ movingPositions then 1 else -1)
  have hLeviOppositeGrading (i : Fin s) : quaternionicChamberGrading leviOpposite i =
      if i ∈ F.moving then quaternionicChamberGrading positiveChamber (movingReindex i)
        else -quaternionicChamberGrading positiveChamber i := by
    have hmem := (hReverseMember (positiveChamber.1 i)).trans (hPositionMember i)
    by_cases hi : i ∈ F.moving
    · have hm := hmem.mpr hi
      simp [leviOpposite, quaternionicChamberGrading, Equiv.trans_apply, hi, hm,
        hPositiveSigns, movingReindex]
    · have hm : reversePositions (positiveChamber.1 i) ∉ movingPositions :=
        fun h ↦ hi (hmem.mp h)
      have hp : positiveChamber.1 i ∉ movingPositions := fun h ↦ hi ((hPositionMember i).mp h)
      simp [leviOpposite, quaternionicChamberGrading, Equiv.trans_apply, hi, hm,
        hReverseFixed _ hp, hp, hPositiveSigns]
  have hLeviMovingReversed (i j : Fin s) (hi : i ∈ F.moving) (hj : j ∈ F.moving)
      (hij : quaternionicChamberGrading positiveChamber i < quaternionicChamberGrading positiveChamber j) :
      quaternionicChamberGrading leviOpposite j < quaternionicChamberGrading leviOpposite i := by
    rw [hPositiveGrading, hPositiveGrading] at hij
    have hpos : positiveChamber.1 i < positiveChamber.1 j := by
      have hval : ((positiveChamber.1 i).val : ℝ) < (positiveChamber.1 j).val := by linarith
      exact_mod_cast hval
    have hrev := hReverseOrder ⟨positiveChamber.1 i, (hPositionMember i).mpr hi⟩
      ⟨positiveChamber.1 j, (hPositionMember j).mpr hj⟩ hpos
    rw [hLeviOppositeGrading, hLeviOppositeGrading, if_pos hj, if_pos hi,
      hPositiveGrading, hPositiveGrading]
    dsimp [movingReindex]
    simp only [Equiv.apply_symm_apply]
    exact (add_lt_add_iff_right (1 : ℝ)).mpr (Nat.cast_lt.mpr (Fin.lt_def.mp hrev))
  have hLeviOppositePositive (i : Fin s) (hi : i ∈ F.moving) :
      0 < quaternionicChamberGrading leviOpposite i := by
    rw [hLeviOppositeGrading, if_pos hi]
    exact hPositiveGradePositive _
  have hLeviOppositeSeparated (i : Fin s) (hi : i ∈ F.moving)
      (j : Fin s) (hj : j ∉ F.moving) :
      |quaternionicChamberGrading leviOpposite j| < quaternionicChamberGrading leviOpposite i := by
    rw [hLeviOppositeGrading, hLeviOppositeGrading, if_neg hj, if_pos hi, abs_neg]
    exact hPositiveGradeSeparated _ ((hMovingReindexMember i).mpr hi) j hj
  have hPositiveGradeInjective : Function.Injective (quaternionicChamberGrading positiveChamber) := by
    intro i j hij
    rw [hPositiveGrading, hPositiveGrading] at hij
    have hval : (positiveChamber.1 i).val = (positiveChamber.1 j).val := by
      exact_mod_cast (add_right_cancel hij)
    exact positiveChamber.1.injective (Fin.ext hval)
  have hLeviMovingOrder (i j : Fin s) (hi : i ∈ F.moving) (hj : j ∈ F.moving) :
      quaternionicChamberGrading leviOpposite i < quaternionicChamberGrading leviOpposite j ↔
        quaternionicChamberGrading positiveChamber j < quaternionicChamberGrading positiveChamber i := by
    constructor
    · intro hij
      rcases lt_trichotomy (quaternionicChamberGrading positiveChamber j)
        (quaternionicChamberGrading positiveChamber i) with h | h | h
      · exact h
      · have hji := hPositiveGradeInjective h
        subst j
        exact (lt_irrefl _ hij).elim
      · exact (not_lt_of_gt (hLeviMovingReversed i j hi hj h) hij).elim
    · exact hLeviMovingReversed j i hj hi
  have hLeviEqualDirectionOrder (p q : Fin s ⊕ Fin s) (heq : ζ p = ζ q)
      (hpq : OrdinaryInduction.splitDiagonalWeights (R := ℝ)
        (quaternionicChamberGrading leviOpposite) p <
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading leviOpposite) q) :
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
        (quaternionicChamberGrading (quaternionicOppositeChamber s positiveChamber)) p <
          OrdinaryInduction.splitDiagonalWeights (R := ℝ)
            (quaternionicChamberGrading (quaternionicOppositeChamber s positiveChamber)) q := by
    rcases p with i | i <;> rcases q with j | j
    · by_cases hi : i ∈ F.moving <;> by_cases hj : j ∈ F.moving <;>
        norm_num [ζ, OrdinaryInduction.splitDiagonalWeights, hi, hj] at heq
      · rw [hOppositeGrading]
        change -quaternionicChamberGrading positiveChamber i < -quaternionicChamberGrading positiveChamber j
        exact neg_lt_neg ((hLeviMovingOrder i j hi hj).mp hpq)
      · simpa [OrdinaryInduction.splitDiagonalWeights, hOppositeGrading,
          hLeviOppositeGrading, hi, hj] using hpq
    · by_cases hi : i ∈ F.moving <;> by_cases hj : j ∈ F.moving <;>
        norm_num [ζ, OrdinaryInduction.splitDiagonalWeights, hi, hj] at heq
      simpa [OrdinaryInduction.splitDiagonalWeights, hOppositeGrading,
        hLeviOppositeGrading, hi, hj] using hpq
    · by_cases hi : i ∈ F.moving <;> by_cases hj : j ∈ F.moving <;>
        norm_num [ζ, OrdinaryInduction.splitDiagonalWeights, hi, hj] at heq
      simpa [OrdinaryInduction.splitDiagonalWeights, hOppositeGrading,
        hLeviOppositeGrading, hi, hj] using hpq
    · by_cases hi : i ∈ F.moving <;> by_cases hj : j ∈ F.moving <;>
        norm_num [ζ, OrdinaryInduction.splitDiagonalWeights, hi, hj] at heq
      · have hji : quaternionicChamberGrading leviOpposite j <
            quaternionicChamberGrading leviOpposite i := by
          simpa only [OrdinaryInduction.splitDiagonalWeights, Algebra.algebraMap_self, RingHom.id_apply, Sum.elim_inr, neg_lt_neg_iff] using hpq
        have hij := (hLeviMovingOrder j i hj hi).mp hji
        simpa [OrdinaryInduction.splitDiagonalWeights, hOppositeGrading] using hij
      · simpa [OrdinaryInduction.splitDiagonalWeights, hOppositeGrading,
          hLeviOppositeGrading, hi, hj] using hpq
  have hLeviRemainingActive (p q : Fin s ⊕ Fin s)
      (hpq : OrdinaryInduction.splitDiagonalWeights (R := ℝ)
        (quaternionicChamberGrading leviOpposite) p <
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading leviOpposite) q)
      (hqp : OrdinaryInduction.splitDiagonalWeights (R := ℝ)
        (quaternionicChamberGrading (quaternionicOppositeChamber s positiveChamber)) q <
          OrdinaryInduction.splitDiagonalWeights (R := ℝ)
            (quaternionicChamberGrading (quaternionicOppositeChamber s positiveChamber)) p) :
      ζ p < ζ q := by
    refine lt_of_le_of_ne (hCentralGradingOrder _ hLeviOppositePositive hLeviOppositeSeparated p q hpq) ?_
    intro heq
    exact not_lt_of_gt (hLeviEqualDirectionOrder p q heq hpq) hqp
  have hLeviComplementCentral (p q : Fin s ⊕ Fin s)
      (hpq : OrdinaryInduction.splitDiagonalWeights (R := ℝ)
        (quaternionicChamberGrading positiveChamber) p <
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading positiveChamber) q)
      (hqp : OrdinaryInduction.splitDiagonalWeights (R := ℝ)
        (quaternionicChamberGrading leviOpposite) q <
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading leviOpposite) p) :
      ζ p = ζ q :=
    le_antisymm
      (hCentralGradingOrder _ (fun i _ ↦ hPositiveGradePositive i) hPositiveGradeSeparated p q hpq)
      (hCentralGradingOrder _ hLeviOppositePositive hLeviOppositeSeparated q p hqp)
  exact ⟨leviOpposite,hLeviRemainingActive,hLeviComplementCentral⟩

end ClassicalFPP.SectionFive.QuaternionicDeformationParameters
