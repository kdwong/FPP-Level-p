import ClassicalFPP.SectionFiveQuaternionicCompactNorm

/-! Nonnegative quaternionic rows recovered from preserved unitary shifted sites. -/

noncomputable section
set_option maxHeartbeats 200000
open ClassicalFPP.SectionFour

namespace ClassicalFPP.SectionFive

private theorem nonnegative_row_of_shifted_sites {r : ℕ}
    (u : Fin r → ℝ) (hu : Antitone u) (hint : ∀ i, ∃ z : ℤ, u i = z)
    (hsites : ∀ i, 2 ≤ u i + r - 1 - 2 * i.val) :
    ∃ a : Weight r, Antitone a ∧ ∀ i, u i = (a i : ℝ) + r + 1 := by
  classical
  cases r with
  | zero =>
    refine ⟨fun i ↦ Fin.elim0 i, ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
  | succ n =>
    choose z hz using hint
    have hbound (i : Fin (n + 1)) : ((n + 1 : ℕ) : ℝ) + 1 ≤ u i := by
      have ht := hsites (Fin.last n)
      have hi := hu (Fin.le_last i)
      simp only [Fin.val_last, Nat.cast_add, Nat.cast_one] at ht ⊢
      linarith
    have hnonneg (i : Fin (n + 1)) : 0 ≤ z i - ((n + 1 : ℕ) : ℤ) - 1 := by
      have hi := hbound i
      rw [hz i] at hi
      have hi' : ((n + 1 : ℕ) : ℤ) + 1 ≤ z i := by exact_mod_cast hi
      omega
    let a : Weight (n + 1) := fun i ↦ (z i - ((n + 1 : ℕ) : ℤ) - 1).toNat
    have hcast (i : Fin (n + 1)) : (a i : ℤ) = z i - ((n + 1 : ℕ) : ℤ) - 1 := by
      have hi := hnonneg i
      dsimp [a]
      omega
    refine ⟨a, ?_, ?_⟩
    · intro i j hij
      have hu' := hu hij
      rw [hz i, hz j] at hu'
      have hz' : z j ≤ z i := by exact_mod_cast hu'
      have hi := hcast i
      have hj := hcast j
      omega
    · intro i
      have hi := congrArg (fun z : ℤ ↦ (z : ℝ)) (hcast i)
      push_cast at hi
      rw [← hz i] at hi
      push_cast
      linarith

/-- A dominant integral unitary weight with the original shifted-site
multiset comes from nonnegative decreasing quaternionic rows, in every rank. -/
theorem quaternionicUnitaryWeight_rows_of_shiftedSites {p q : ℕ}
    (a : Weight p) (b : Weight q) (μ : UnitaryWeight p q) (hμ : μ.IsDominantIntegral)
    (hsites : unitaryShiftedSites μ = unitaryShiftedSites (quaternionicUnitaryWeight a b)) :
    ∃ (a' : Weight p) (b' : Weight q), Antitone a' ∧ Antitone b' ∧
      quaternionicUnitaryWeight a' b' = μ ∧ sites a' b' = sites a b := by
  have hmin (x : ℝ) (hx : x ∈ unitaryShiftedSites μ) : 2 ≤ x := by
    rw [hsites, quaternionicUnitaryWeight_shiftedSites] at hx
    obtain ⟨n, hn, rfl⟩ := Multiset.mem_map.mp hx
    rcases Multiset.mem_add.mp hn with hn | hn
    · obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hn
      have hi := i.isLt
      have hs : 2 ≤ site a i := by dsimp [site]; omega
      exact_mod_cast hs
    · obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hn
      have hj := j.isLt
      have hs : 2 ≤ site b j := by dsimp [site]; omega
      exact_mod_cast hs
  have ht (i : Fin p) : 2 ≤ μ.top i + p - 1 - 2 * i.val := by
    apply hmin
    change unitaryTopSite μ i ∈ unitaryShiftedSites μ
    simp only [unitaryShiftedSites, Multiset.mem_add]
    exact Or.inl (Multiset.mem_map.mpr ⟨i, by simp, rfl⟩)
  have hb (j : Fin q) : 2 ≤ μ.bottom j + q - 1 - 2 * j.val := by
    apply hmin
    change unitaryBottomSite μ j ∈ unitaryShiftedSites μ
    simp only [unitaryShiftedSites, Multiset.mem_add]
    exact Or.inr (Multiset.mem_map.mpr ⟨j, by simp, rfl⟩)
  obtain ⟨a', ha', htop⟩ := nonnegative_row_of_shifted_sites μ.top hμ.1 hμ.2.2.1 ht
  obtain ⟨b', hb', hbottom⟩ := nonnegative_row_of_shifted_sites μ.bottom hμ.2.1 hμ.2.2.2 hb
  have hw : quaternionicUnitaryWeight a' b' = μ :=
    congrArg₂ UnitaryWeight.mk (funext fun i ↦ (htop i).symm) (funext fun j ↦ (hbottom j).symm)
  have hmaps : (sites a' b').map (fun n : ℕ ↦ (n : ℝ)) = (sites a b).map (fun n : ℕ ↦ (n : ℝ)) :=
    (quaternionicUnitaryWeight_shiftedSites a' b').symm.trans
      ((congrArg unitaryShiftedSites hw).trans
        (hsites.trans (quaternionicUnitaryWeight_shiftedSites a b)))
  exact ⟨a', b', ha', hb', hw, Multiset.map_injective Nat.cast_injective hmaps⟩

end ClassicalFPP.SectionFive
