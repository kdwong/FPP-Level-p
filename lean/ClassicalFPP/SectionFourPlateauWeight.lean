import ClassicalFPP.SectionFourLemma47
import ClassicalFPP.SectionFourTrivialAmbient

/-! The normalized weight on the retained interval in Proposition 4.10. -/

noncomputable section

namespace ClassicalFPP.SectionFour

open EnlargedCompactWeight

set_option autoImplicit false
set_option maxHeartbeats 1800000

private abbrev PlateauCoordinates (m q s j b : ℕ) :=
  Fin m ⊕ (Fin q ⊕ (Fin s ⊕ (Fin j ⊕ (Fin b ⊕ (Fin s ⊕ Fin q)))))

private def plateauOrder (m q s j b : ℕ) :
    Coordinates (s + q) j b m ≃ PlateauCoordinates m q s j b :=
  (Equiv.sumCongr (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm)
    (Equiv.refl ((Fin j ⊕ Fin b) ⊕ Fin m))).trans
  { toFun := fun
      | .inl (.inl (.inl i)) => .inr (.inr (.inl i))
      | .inl (.inl (.inr i)) => .inr (.inl i)
      | .inl (.inr (.inl i)) => .inr (.inr (.inr (.inr (.inr (.inl i)))))
      | .inl (.inr (.inr i)) => .inr (.inr (.inr (.inr (.inr (.inr i)))))
      | .inr (.inl (.inl i)) => .inr (.inr (.inr (.inl i)))
      | .inr (.inl (.inr i)) => .inr (.inr (.inr (.inr (.inl i))))
      | .inr (.inr i) => .inl i
    invFun := fun
      | .inl i => .inr (.inr i)
      | .inr (.inl i) => .inl (.inl (.inr i))
      | .inr (.inr (.inl i)) => .inl (.inl (.inl i))
      | .inr (.inr (.inr (.inl i))) => .inr (.inl (.inl i))
      | .inr (.inr (.inr (.inr (.inl i)))) => .inr (.inl (.inr i))
      | .inr (.inr (.inr (.inr (.inr (.inl i))))) => .inl (.inr (.inl i))
      | .inr (.inr (.inr (.inr (.inr (.inr i))))) => .inl (.inr (.inr i))
    left_inv := by rintro (((i | i) | (i | i)) | ((i | i) | i)) <;> rfl
    right_inv := by rintro (i | i | i | i | i | i | i) <;> rfl }

private def prependFin {a b : ℕ} {T : Type} (e : T ≃ Fin b) : (Fin a ⊕ T) ≃ Fin (a + b) :=
  (Equiv.sumCongr (Equiv.refl _) e).trans finSumFinEquiv

private def plateauOrderFin (m q s j b : ℕ) :
    PlateauCoordinates m q s j b ≃ Fin (m + (q + (s + (j + (b + (s + q)))))) :=
  prependFin (prependFin (prependFin (prependFin (prependFin finSumFinEquiv))))

private theorem prependFin_val_left {a b : ℕ} {T : Type} (e : T ≃ Fin b) (i : Fin a) :
    (prependFin e (.inl i)).val = i.val := by simp [prependFin, finSumFinEquiv_apply_left]

private theorem prependFin_val_right {a b : ℕ} {T : Type} (e : T ≃ Fin b) (i : T) :
    (prependFin (a := a) e (.inr i)).val = a + (e i).val := by
  simp [prependFin, finSumFinEquiv_apply_right]

/-- After subtracting the determinant shift, the retained interval
has exactly the enlarged product weight of the trivial-line argument. -/
theorem plateau_exists_enlarged_weight {n p s j b : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hp : IsUpperPlateau μ p) (hlen : 2 * s + j + b = centralRank μ)
    (hform : ∀ i : Fin (centralRank μ), centralWeight μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) :
    let q := retainedNegativeCount μ p
    let m := p - q
    let N := p + centralRank μ + q
    ∃ e : Coordinates (s + q) j b m ≃ Fin N, ∀ a,
      μ (plateauInterval μ hp (e a)) -
        (((positiveIndices μ).card : ℤ) - (negativeIndices μ).card - m) =
      (original (j := j) (b := b) (m := m) ((m : ℤ) + 1) (enlargedPlaneDegrees μ p s)).row a := by
  intro q m N
  have hq : q ≤ p := retainedNegativeCount_le_plateau μ hμ p
  have hmq : m + q = p := by dsimp [m]; omega
  have hN : m + (q + (s + (j + (b + (s + q))))) = N := by dsimp [N]; omega
  let e := (plateauOrder m q s j b).trans ((plateauOrderFin m q s j b).trans (finCongr hN))
  refine ⟨e, ?_⟩
  let w := original (j := j) (b := b) (m := m) ((m : ℤ) + 1) (enlargedPlaneDegrees μ p s)
  let shift : ℤ := ((positiveIndices μ).card : ℤ) - (negativeIndices μ).card - m
  change ∀ a, μ (plateauInterval μ hp (e a)) - shift = w.row a
  have upper (a : Coordinates (s + q) j b m) (ha : (e a).val < p) :
      μ (plateauInterval μ hp (e a)) - shift = (m : ℤ) + 1 := by
    exact plateau_normalized_weight_upper μ hp (e a) ha
  have center (a : Coordinates (s + q) j b m) (i : Fin (centralRank μ))
      (ha : (e a).val = p + i.val) :
      μ (plateauInterval μ hp (e a)) - shift = centralWeight μ i + m := by
    have he : e a = ⟨p + i.val, by have := i.isLt; dsimp [N]; omega⟩ := Fin.ext ha
    rw [he]
    exact plateau_normalized_weight_central μ hp i
  have negative (a : Coordinates (s + q) j b m) (i : Fin q)
      (ha : (e a).val = p + centralRank μ + i.val) :
      μ (plateauInterval μ hp (e a)) - shift = (m : ℤ) + 1 - plateauPlaneDegree μ p i := by
    have he : e a = ⟨p + centralRank μ + i.val, by have := i.isLt; dsimp [N]; omega⟩ := Fin.ext ha
    rw [he]
    have hr := plateau_normalized_weight_negative μ hμ hp i
    have hge : i.val + 1 ≤ pairPosition μ p i := by
      have h (r : ℕ) (hr : r < q) :
          r + 1 ≤ pairPosition μ p ⟨r, hr⟩ := by
        induction r with
        | zero => exact (pairPosition_bounds μ hμ p ⟨0, hr⟩).1
        | succ r ih =>
          have hr' : r < q := by omega
          have hs := pairPosition_strictMono μ hμ p
            (show (⟨r, hr'⟩ : Fin q) < ⟨r + 1, hr⟩ from Nat.lt_succ_self _)
          have := ih hr'
          omega
      exact h i.val i.isLt
    simpa only [shift, m, q, plateauPlaneDegree, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hge, Nat.cast_ofNat, Nat.cast_one] using hr
  have evalue (a : Coordinates (s + q) j b m) :
      (e a).val = (plateauOrderFin m q s j b (plateauOrder m q s j b a)).val := rfl
  have hlow (i : Fin s) : s + j + b + i.val < centralRank μ := by have := i.isLt; omega
  rintro ((a | a) | ((a | a) | a))
  · obtain ⟨a, rfl⟩ := (finSumFinEquiv (m := s) (n := q)).surjective a
    rcases a with a | a
    · rw [center _ ⟨a.val, by have := a.isLt; omega⟩ (by
          simp [evalue, plateauOrder, plateauOrderFin, prependFin_val_left, prependFin_val_right]
          omega)]
      rw [hform, if_pos (by change a.val < s + j; have := a.isLt; omega)]
      simp [w, original, row, add_comm]
    · exact upper _ (by
        simp [evalue, plateauOrder, plateauOrderFin, prependFin_val_left, prependFin_val_right]
        have := a.isLt
        omega)
  · obtain ⟨a, rfl⟩ := (finSumFinEquiv (m := s) (n := q)).surjective a
    rcases a with a | a
    · rw [center _ ⟨s + j + b + a.val, hlow a⟩ (by
          simp [evalue, plateauOrder, plateauOrderFin, prependFin_val_right,
            finSumFinEquiv_apply_left]
          omega)]
      rw [hform, if_neg (by change ¬ s + j + b + a.val < s + j; omega),
        if_neg (by change ¬ s + j + b + a.val < s + j + b; omega)]
      simp only [w, original, row, Sum.elim_inl, Sum.elim_inr, enlargedPlaneDegrees,
        Function.comp_apply, Equiv.symm_apply_apply, Nat.cast_ofNat]
      omega
    · rw [negative _ a (by
          simp [evalue, plateauOrder, plateauOrderFin, prependFin_val_right, finSumFinEquiv_apply_right]
          omega)]
      simp only [w, original, row, Sum.elim_inl, Sum.elim_inr, enlargedPlaneDegrees,
        Function.comp_apply, Equiv.symm_apply_apply]
  · rw [center _ ⟨s + a.val, by have := a.isLt; omega⟩ (by
        simp [evalue, plateauOrder, plateauOrderFin, prependFin_val_left, prependFin_val_right]
        omega)]
    rw [hform, if_pos (by have := a.isLt; simp)]
    simp [w, original, row, add_comm]
  · rw [center _ ⟨s + j + a.val, by have := a.isLt; omega⟩ (by
        simp [evalue, plateauOrder, plateauOrderFin, prependFin_val_left, prependFin_val_right]
        omega)]
    rw [hform, if_neg (by simp), if_pos (by have := a.isLt; simp)]
    simp [w, original, row]
  · exact upper _ (by
      simp [evalue, plateauOrder, plateauOrderFin, prependFin_val_left]
      have := a.isLt
      omega)

end ClassicalFPP.SectionFour
