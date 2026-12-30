import AlgebraicFPP.Symplectic.ChamberSignedOrder
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.Rev
import Mathlib.Order.Preorder.Finite

/-! Uniqueness of an ordered chamber, adjacent exchanges and regular flags. -/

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

theorem hPermutationSingleSwap (π ρ : Equiv.Perm (Fin s)) (u v : Fin s)
    (huv : π u < π v) (hvu : ρ v < ρ u)
    (hother : ∀ i j : Fin s, (i ≠ u ∧ i ≠ v) ∨ (j ≠ u ∧ j ≠ v) →
      (π i < π j ↔ ρ i < ρ j)) :
    (π v).val = (π u).val + 1 ∧ ρ = π.trans (Equiv.swap (π u) (π v)) := by
  have hne : u ≠ v := fun h ↦ (ne_of_lt huv) (congrArg π h)
  have hu : Finset.univ.filter (fun j ↦ ρ j < ρ u) =
      insert v (Finset.univ.filter (fun j ↦ π j < π u)) := by
    ext j
    by_cases hju : j = u
    · subst j
      simp [hne]
    by_cases hjv : j = v
    · subst j
      simp [hvu]
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      hjv, false_or] using (hother j u (Or.inl ⟨hju, hjv⟩)).symm
  have hv : Finset.univ.filter (fun j ↦ ρ j < ρ v) =
      (Finset.univ.filter (fun j ↦ π j < π v)).erase u := by
    ext j
    by_cases hju : j = u
    · subst j
      simp [not_lt_of_gt hvu]
    by_cases hjv : j = v
    · subst j
      simp
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      hju, ne_eq, not_false_eq_true, true_and] using (hother j v (Or.inl ⟨hju, hjv⟩)).symm
  have hnu : v ∉ Finset.univ.filter (fun j ↦ π j < π u) := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using not_lt_of_gt huv
  have hmv : u ∈ Finset.univ.filter (fun j ↦ π j < π v) := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using huv
  have hru : (ρ u).val = (π u).val + 1 := by
    rw [← hPermutationRankCard ρ u, hu, Finset.card_insert_of_notMem hnu,
      hPermutationRankCard π u]
  have hrv : (ρ v).val + 1 = (π v).val := by
    rw [← hPermutationRankCard ρ v, hv, Finset.card_erase_add_one hmv,
      hPermutationRankCard π v]
  have hadj : (π v).val = (π u).val + 1 := by
    have h₁ : (π u).val < (π v).val := huv
    have h₂ : (ρ v).val < (ρ u).val := hvu
    omega
  refine ⟨hadj, ?_⟩
  apply Equiv.ext
  intro i
  by_cases hiu : i = u
  · subst i
    simp only [Equiv.trans_apply, Equiv.swap_apply_left]
    apply Fin.ext
    omega
  by_cases hiv : i = v
  · subst i
    simp only [Equiv.trans_apply, Equiv.swap_apply_right]
    apply Fin.ext
    omega
  have hset : Finset.univ.filter (fun j ↦ π j < π i) =
      Finset.univ.filter (fun j ↦ ρ j < ρ i) := by
    ext j
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
      hother j i (Or.inr ⟨hiu, hiv⟩)
  rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (π.injective.ne hiu) (π.injective.ne hiv)]
  apply Fin.ext
  rw [← hPermutationRankCard π i, ← hPermutationRankCard ρ i, hset]

theorem hChamberOrderUnique (a b : QuaternionicOrdinaryChamber s)
    (hab : ∀ p q : Fin s ⊕ Fin s,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading a) p <
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading a) q ↔
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading b) p <
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading b) q) :
    a = b := by
  have hpositions (i j : Fin s) : a.1 i < a.1 j ↔ b.1 i < b.1 j := by
    have h := hSignedOrderAbs (quaternionicChamberGrading a) (quaternionicChamberGrading b)
      (hChamberGradeNonzero a) (hChamberGradeNonzero b) hab i j
    simpa only [hChamberGradeAbs, add_lt_add_iff_right, Nat.cast_lt, Fin.val_fin_lt] using h
  have hp : a.1 = b.1 := hPermutationOrderUnique a.1 b.1 hpositions
  have hsigns (i : Fin s) : a.2 (a.1 i) = b.2 (b.1 i) := by
    have h := hSignedOrderSign (quaternionicChamberGrading a)
      (quaternionicChamberGrading b) hab i
    have hpa : (0 : ℝ) < ((a.1 i).val : ℝ) + 1 := by positivity
    have hpb : (0 : ℝ) < ((b.1 i).val : ℝ) + 1 := by positivity
    rcases Int.units_eq_one_or (a.2 (a.1 i)) with ha | ha <;>
      rcases Int.units_eq_one_or (b.2 (b.1 i)) with hb | hb
    · exact ha.trans hb.symm
    · have hna : 0 < quaternionicChamberGrading a i := by
        simpa only [quaternionicChamberGrading, ha, Units.val_one, Int.cast_one, one_mul] using hpa
      have hnb : ¬0 < quaternionicChamberGrading b i := by
        simpa only [quaternionicChamberGrading, hb, Units.val_neg, Units.val_one,
          Int.cast_neg, Int.cast_one, neg_one_mul, not_lt] using (neg_nonpos.mpr hpb.le)
      exact False.elim (hnb (h.mp hna))
    · have hna : ¬0 < quaternionicChamberGrading a i := by
        simpa only [quaternionicChamberGrading, ha, Units.val_neg, Units.val_one,
          Int.cast_neg, Int.cast_one, neg_one_mul, not_lt] using (neg_nonpos.mpr hpa.le)
      have hnb : 0 < quaternionicChamberGrading b i := by
        simpa only [quaternionicChamberGrading, hb, Units.val_one, Int.cast_one, one_mul] using hpb
      exact False.elim (hna (h.mpr hnb))
    · exact ha.trans hb.symm
  apply Prod.ext hp
  funext j
  simpa only [← hp, Equiv.apply_symm_apply] using hsigns (a.1.symm j)

theorem hRegularFlagChamber (x : Fin s → ℝ)
    (hx : Function.Injective (OrdinaryInduction.splitDiagonalWeights (R := ℝ) x)) :
    ∃ a : QuaternionicOrdinaryChamber s, ∀ p q : Fin s ⊕ Fin s,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading a) p <
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading a) q ↔
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) x p <
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) x q := by
  have hne (i : Fin s) : x i ≠ 0 := by
    intro hi
    have he : (Sum.inl i : Fin s ⊕ Fin s) = Sum.inr i :=
      hx (by change x i = -x i; rw [hi, neg_zero])
    cases he
  have habs : Function.Injective (fun i ↦ |x i|) := by
    intro i j hij
    rcases abs_eq_abs.mp hij with he | he
    · exact Sum.inl.inj (hx he)
    · have h : (Sum.inl i : Fin s ⊕ Fin s) = Sum.inr j := hx he
      cases h
  let p := Tuple.sort (fun i ↦ |x i|)
  have hsort : StrictMono (fun i ↦ |x (p i)|) := by
    intro i j hij
    refine lt_of_le_of_ne (Tuple.monotone_sort (fun i ↦ |x i|) hij.le) ?_
    intro he
    exact (ne_of_lt hij) (p.injective (habs he))
  let a : QuaternionicOrdinaryChamber s :=
    (p.symm, fun i ↦ if 0 < x (p i) then 1 else -1)
  let r (i : Fin s) : ℝ := ((p.symm i).val : ℝ) + 1
  have hr (i j : Fin s) : r i < r j ↔ |x i| < |x j| := by
    have h := hsort.lt_iff_lt (a := p.symm i) (b := p.symm j)
    simpa only [r, Function.comp_apply, Equiv.apply_symm_apply,
      add_lt_add_iff_right, Nat.cast_lt, Fin.val_fin_lt] using h.symm
  have hg (i : Fin s) : quaternionicChamberGrading a i =
      if 0 < x i then r i else -r i := by
    by_cases hi : 0 < x i <;>
      simp [a, quaternionicChamberGrading, r, hi]
  have hsigned (u : Fin s ⊕ Fin s) :
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading a) u =
        if 0 < OrdinaryInduction.splitDiagonalWeights (R := ℝ) x u then
          r (Sum.elim id id u) else -r (Sum.elim id id u) := by
    rcases u with i | i
    · exact hg i
    · change -quaternionicChamberGrading a i = if 0 < -x i then r i else -r i
      rw [hg]
      by_cases hi : 0 < x i
      · have hn : ¬0 < -x i := by linarith
        simp only [if_pos hi, if_neg hn]
      · have hn : 0 < -x i := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hi) (hne i))
        simp only [if_neg hi, if_pos hn, neg_neg]
  have hmag (u : Fin s ⊕ Fin s) :
      |OrdinaryInduction.splitDiagonalWeights (R := ℝ) x u| = |x (Sum.elim id id u)| := by
    cases u <;> simp only [OrdinaryInduction.splitDiagonalWeights, Algebra.algebraMap_self, RingHom.id_apply, id_eq, Sum.elim_inl,
      Sum.elim_inr, abs_neg]
  have hsignOrder (u v U V : ℝ) (hu : u ≠ 0) (hv : v ≠ 0)
      (hU : 0 < U) (hV : 0 < V)
      (hUV : U < V ↔ |u| < |v|) (hVU : V < U ↔ |v| < |u|) :
      (if 0 < u then U else -U) < (if 0 < v then V else -V) ↔ u < v := by
    by_cases hup : 0 < u <;> by_cases hvp : 0 < v
    · simpa only [if_pos hup, if_pos hvp, abs_of_pos hup, abs_of_pos hvp] using hUV
    · have hvn : v < 0 := lt_of_le_of_ne (le_of_not_gt hvp) hv
      simp only [if_pos hup, if_neg hvp]
      exact iff_of_false (by linarith) (by linarith)
    · have hun : u < 0 := lt_of_le_of_ne (le_of_not_gt hup) hu
      simp only [if_neg hup, if_pos hvp]
      exact iff_of_true (by linarith) (by linarith)
    · have hun : u < 0 := lt_of_le_of_ne (le_of_not_gt hup) hu
      have hvn : v < 0 := lt_of_le_of_ne (le_of_not_gt hvp) hv
      simpa only [if_neg hup, if_neg hvp, neg_lt_neg_iff,
        abs_of_neg hun, abs_of_neg hvn] using hVU
  refine ⟨a, fun u v ↦ ?_⟩
  rw [hsigned, hsigned]
  apply hsignOrder
  · rcases u with i | i
    · exact hne i
    · exact neg_ne_zero.mpr (hne i)
  · rcases v with i | i
    · exact hne i
    · exact neg_ne_zero.mpr (hne i)
  · dsimp [r]
    positivity
  · dsimp [r]
    positivity
  · simpa only [hmag] using hr (Sum.elim id id u) (Sum.elim id id v)
  · simpa only [hmag] using hr (Sum.elim id id v) (Sum.elim id id u)

end ClassicalFPP.SectionFive.Chamber
