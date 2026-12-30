import ClassicalFPP.SectionFiveQuaternionicKnappSteinData
import ClassicalFPP.SectionFourSplitFlagCrossings

/-! Signs, absolute values and the order of a signed symplectic chamber. -/

noncomputable section
open ClassicalFPP.SectionFour
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 3400
set_option maxHeartbeats 790000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive.Chamber
variable {s : ℕ}

theorem hChamberGradeAbs (a : QuaternionicOrdinaryChamber s) (i : Fin s) :
    |quaternionicChamberGrading a i| = ((a.1 i).val : ℝ) + 1 := by
  have hpos : (0 : ℝ) < ((a.1 i).val : ℝ) + 1 := by positivity
  rcases Int.units_eq_one_or (a.2 (a.1 i)) with hu | hu <;>
    simp only [quaternionicChamberGrading, hu, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one, neg_mul, one_mul, abs_neg, abs_of_pos hpos]

theorem hChamberGradePositive (a : QuaternionicOrdinaryChamber s) (j : Fin s) :
    0 < quaternionicChamberGrading a j ↔ 0 < ((a.2 (a.1 j) : ℤ) : ℝ) := by
  have hr : (0 : ℝ) < ((a.1 j).val : ℝ) + 1 := by positivity
  simp only [quaternionicChamberGrading, mul_pos_iff, hr, not_lt_of_gt hr,
    and_true, and_false, or_false]

theorem hChamberParameterSign (a : QuaternionicOrdinaryChamber s) (x : Fin s → ℝ) (j : Fin s) :
    quaternionicChamberExponents a x (a.1 j) =
      if 0 < quaternionicChamberGrading a j then x j else -x j := by
  rcases Int.units_eq_one_or (a.2 (a.1 j)) with hu | hu
  · have hp : 0 < quaternionicChamberGrading a j :=
      (hChamberGradePositive a j).mpr (by norm_num [hu])
    simp only [quaternionicChamberExponents, Equiv.symm_apply_apply, hu,
      Units.val_one, Int.cast_one, one_mul, if_pos hp]
  · have hn : ¬0 < quaternionicChamberGrading a j := by
      rw [hChamberGradePositive]
      norm_num [hu]
    simp only [quaternionicChamberExponents, Equiv.symm_apply_apply, hu,
      Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, if_neg hn]

theorem hChamberPositiveAxisParameter (a : QuaternionicOrdinaryChamber s) (x : Fin s → ℝ)
    (p : Fin s ⊕ Fin s)
    (hp : 0 < OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading a) p) :
    quaternionicChamberExponents a x (a.1 (Sum.elim id id p)) =
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) x p := by
  rcases p with j | j
  · change 0 < quaternionicChamberGrading a j at hp
    change quaternionicChamberExponents a x (a.1 j) = x j
    rw [hChamberParameterSign, if_pos hp]
  · change 0 < -quaternionicChamberGrading a j at hp
    have hn : ¬0 < quaternionicChamberGrading a j := by linarith
    change quaternionicChamberExponents a x (a.1 j) = -x j
    rw [hChamberParameterSign, if_neg hn]

theorem hChamberGradeNonzero (a : QuaternionicOrdinaryChamber s) (i : Fin s) :
    quaternionicChamberGrading a i ≠ 0 := by
  intro hz
  have h := hChamberGradeAbs a i
  rw [hz, abs_zero] at h
  have hi : (0 : ℝ) ≤ ((a.1 i).val : ℝ) := Nat.cast_nonneg _
  linarith

theorem hChamberGradeAbsInjective (a : QuaternionicOrdinaryChamber s) :
    Function.Injective (fun i ↦ |quaternionicChamberGrading a i|) := by
  intro i j he
  change |quaternionicChamberGrading a i| = |quaternionicChamberGrading a j| at he
  rw [hChamberGradeAbs, hChamberGradeAbs] at he
  apply a.1.injective
  apply Fin.ext
  exact_mod_cast (add_right_cancel he)

theorem hChamberGradeSignedInjective (a : QuaternionicOrdinaryChamber s) :
    Function.Injective (OrdinaryInduction.splitDiagonalWeights (R := ℝ)
      (quaternionicChamberGrading a)) := by
  intro p q he
  have hi : Sum.elim id id p = Sum.elim id id q := by
    apply hChamberGradeAbsInjective a
    have h := congrArg abs he
    cases p <;> cases q <;>
      simpa only [OrdinaryInduction.splitDiagonalWeights, Algebra.algebraMap_self, RingHom.id_apply,
        Sum.elim_inl, Sum.elim_inr, id_eq, abs_neg] using h
  rcases p with i | i <;> rcases q with j | j
  · exact congrArg Sum.inl hi
  · change i = j at hi
    subst j
    change quaternionicChamberGrading a i = -quaternionicChamberGrading a i at he
    exact False.elim (hChamberGradeNonzero a i (by linarith))
  · change i = j at hi
    subst j
    change -quaternionicChamberGrading a i = quaternionicChamberGrading a i at he
    exact False.elim (hChamberGradeNonzero a i (by linarith))
  · exact congrArg Sum.inr hi

theorem hSignedOrderSign (x y : Fin s → ℝ)
    (hxy : ∀ p q : Fin s ⊕ Fin s,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) x p <
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) x q ↔
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) y p <
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) y q)
    (i : Fin s) : 0 < x i ↔ 0 < y i := by
  have h := hxy (.inr i) (.inl i)
  change -x i < x i ↔ -y i < y i at h
  constructor
  · intro hi
    have hy := h.mp (by linarith)
    linarith
  · intro hi
    have hx := h.mpr (by linarith)
    linarith

theorem hSignedOrderAbs (x y : Fin s → ℝ)
    (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (hxy : ∀ p q : Fin s ⊕ Fin s,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) x p <
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) x q ↔
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) y p <
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) y q)
    (i j : Fin s) : |x i| < |x j| ↔ |y i| < |y j| := by
  have hnegative (k : Fin s) (hk : ¬0 < x k) : x k < 0 ∧ y k < 0 := by
    have hny : ¬0 < y k := fun h ↦ hk ((hSignedOrderSign x y hxy k).mpr h)
    exact ⟨lt_of_le_of_ne (le_of_not_gt hk) (hx k),
      lt_of_le_of_ne (le_of_not_gt hny) (hy k)⟩
  by_cases hi : 0 < x i <;> by_cases hj : 0 < x j
  · have hyi := (hSignedOrderSign x y hxy i).mp hi
    have hyj := (hSignedOrderSign x y hxy j).mp hj
    simpa only [OrdinaryInduction.splitDiagonalWeights, Algebra.algebraMap_self, RingHom.id_apply, Sum.elim_inl,
      abs_of_pos hi, abs_of_pos hj, abs_of_pos hyi, abs_of_pos hyj] using hxy (.inl i) (.inl j)
  · have hyi := (hSignedOrderSign x y hxy i).mp hi
    obtain ⟨hxj, hyj⟩ := hnegative j hj
    simpa only [OrdinaryInduction.splitDiagonalWeights, Algebra.algebraMap_self, RingHom.id_apply, Sum.elim_inl, Sum.elim_inr,
      abs_of_pos hi, abs_of_neg hxj, abs_of_pos hyi, abs_of_neg hyj] using hxy (.inl i) (.inr j)
  · obtain ⟨hxi, hyi⟩ := hnegative i hi
    have hyj := (hSignedOrderSign x y hxy j).mp hj
    simpa only [OrdinaryInduction.splitDiagonalWeights, Algebra.algebraMap_self, RingHom.id_apply, Sum.elim_inl, Sum.elim_inr,
      abs_of_neg hxi, abs_of_pos hj, abs_of_neg hyi, abs_of_pos hyj] using hxy (.inr i) (.inl j)
  · obtain ⟨hxi, hyi⟩ := hnegative i hi
    obtain ⟨hxj, hyj⟩ := hnegative j hj
    simpa only [OrdinaryInduction.splitDiagonalWeights, Algebra.algebraMap_self, RingHom.id_apply, Sum.elim_inr,
      abs_of_neg hxi, abs_of_neg hxj, abs_of_neg hyi, abs_of_neg hyj] using hxy (.inr i) (.inr j)

theorem hAbsoluteRefinement (x c : Fin s → ℝ)
    (href : ∀ p q : Fin s ⊕ Fin s,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) c p <
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) c q →
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) x p <
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) x q)
    (i j : Fin s) (hij : |c i| < |c j|) : |x i| < |x j| := by
  by_cases hj : 0 ≤ c j
  · have hi : c i < c j := by simpa only [abs_of_nonneg hj] using (le_abs_self (c i)).trans_lt hij
    have hni : -c i < c j := by simpa only [abs_of_nonneg hj] using (neg_le_abs (c i)).trans_lt hij
    have hx := href (.inl i) (.inl j) hi
    have hnx := href (.inr i) (.inl j) hni
    have habs : |x i| < x j := abs_lt.mpr ⟨by change -x i < x j at hnx; linarith, hx⟩
    exact habs.trans_le (le_abs_self (x j))
  · have hj' : c j < 0 := lt_of_not_ge hj
    have hi : c i < -c j := by simpa only [abs_of_neg hj'] using (le_abs_self (c i)).trans_lt hij
    have hni : -c i < -c j := by simpa only [abs_of_neg hj'] using (neg_le_abs (c i)).trans_lt hij
    have hx := href (.inl i) (.inr j) hi
    have hnx := href (.inr i) (.inr j) hni
    have habs : |x i| < -x j := abs_lt.mpr ⟨by change -x i < -x j at hnx; linarith, hx⟩
    exact habs.trans_le (neg_le_abs (x j))

theorem hPermutationRankCard (π : Equiv.Perm (Fin s)) (i : Fin s) :
    (Finset.univ.filter (fun j ↦ π j < π i)).card = (π i).val := by
  have hmap : (Finset.univ.filter (fun j ↦ π j < π i)).map π.toEmbedding = Finset.Iio (π i) := by
    ext j
    constructor
    · intro hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
      exact Finset.mem_Iio.mpr (Finset.mem_filter.mp hk).2
    · intro hj
      refine Finset.mem_map.mpr ⟨π.symm j, ?_, π.apply_symm_apply j⟩
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
        using Finset.mem_Iio.mp hj
  calc
    (Finset.univ.filter (fun j ↦ π j < π i)).card =
        ((Finset.univ.filter (fun j ↦ π j < π i)).map π.toEmbedding).card :=
      (Finset.card_map π.toEmbedding).symm
    _ = (Finset.Iio (π i)).card := congrArg Finset.card hmap
    _ = (π i).val := Fin.card_Iio (π i)

theorem hPermutationOrderUnique (π ρ : Equiv.Perm (Fin s))
    (horder : ∀ i j : Fin s, π i < π j ↔ ρ i < ρ j) : π = ρ := by
  have hmono : StrictMono (fun i ↦ ρ (π.symm i)) := by
    intro i j hij
    apply (horder _ _).mp
    simpa only [Equiv.apply_symm_apply] using hij
  apply Equiv.ext
  intro i
  have h := congrFun hmono.eq_id (π i)
  simpa only [Equiv.symm_apply_apply, id_eq] using h.symm

theorem hRealAbsSignEq (x y : ℝ) (habs : |x| = |y|) (hsign : 0 < x ↔ 0 < y) : x = y := by
  rcases abs_eq_abs.mp habs with h | h
  · exact h
  · by_cases hx : 0 < x
    · have hy := hsign.mp hx
      linarith
    · have hy : ¬0 < y := fun hy ↦ hx (hsign.mpr hy)
      have hx' := le_of_not_gt hx
      have hy' := le_of_not_gt hy
      linarith

theorem hSignedAbsoluteWeight (x : Fin s → ℝ) (p : Fin s ⊕ Fin s) :
    |OrdinaryInduction.splitDiagonalWeights (R := ℝ) x p| = |x (Sum.elim id id p)| := by
  cases p <;> simp only [OrdinaryInduction.splitDiagonalWeights, Algebra.algebraMap_self, RingHom.id_apply, id_eq, Sum.elim_inl,
    Sum.elim_inr, abs_neg]

theorem hSignedOppositeWeight (x : Fin s → ℝ) (p : Fin s ⊕ Fin s) :
    OrdinaryInduction.splitDiagonalWeights (R := ℝ) x (oppositeSignedSplitAxis p) =
      -OrdinaryInduction.splitDiagonalWeights (R := ℝ) x p := by
  cases p <;> simp only [oppositeSignedSplitAxis, OrdinaryInduction.splitDiagonalWeights,
    Sum.elim_inl, Sum.elim_inr, neg_neg]

theorem hSignedOppositeAxis (p : Fin s ⊕ Fin s) :
    Sum.elim id id (oppositeSignedSplitAxis p) = Sum.elim id id p := by cases p <;> rfl

theorem hSignedOrderPositiveAxis (x y : Fin s → ℝ)
    (hxy : ∀ p q : Fin s ⊕ Fin s,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) x p <
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) x q ↔
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) y p <
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) y q)
    (p : Fin s ⊕ Fin s) :
    0 < OrdinaryInduction.splitDiagonalWeights (R := ℝ) x p ↔
      0 < OrdinaryInduction.splitDiagonalWeights (R := ℝ) y p := by
  have h := hxy (oppositeSignedSplitAxis p) p
  simp only [hSignedOppositeWeight] at h
  constructor
  · intro hp
    have hy := h.mp (by linarith)
    linarith
  · intro hp
    have hx := h.mpr (by linarith)
    linarith

end ClassicalFPP.SectionFive.Chamber
