import ClassicalFPP.SectionFourRectangleBoundaryRows

/-! A safe rectangular direction applies to every supplied dominant witness. -/

noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000

namespace ClassicalFPP.SectionFour

/-- Dominance after a directional shift implies the two strict inequalities
at the changed coordinates of the original unitary weight. -/
theorem unitaryWeight_directionalStrict_of_shift_dominant {p q : ℕ}
    (ζ : UnitaryWeight p q) (ε : UnitaryDirection) (i : Fin p) (j : Fin q)
    (h : (ζ.shift ε i j).IsDominantIntegral) : ζ.DirectionalStrict ε i j := by
  cases ε with
  | plus =>
    constructor
    · intro u hu
      have hh := h.1 hu.le
      simp [UnitaryWeight.shift, ne_of_lt hu, (ne_of_lt hu).symm] at hh
      linarith
    · intro v hv
      have hh := h.2.1 hv.le
      simp [UnitaryWeight.shift, ne_of_gt hv, (ne_of_gt hv).symm] at hh
      linarith
  | minus =>
    constructor
    · intro u hu
      have hh := h.1 hu.le
      simp [UnitaryWeight.shift, ne_of_gt hu, (ne_of_gt hu).symm] at hh
      linarith
    · intro v hv
      have hh := h.2.1 hv.le
      simp [UnitaryWeight.shift, ne_of_lt hv, (ne_of_lt hv).symm] at hh
      linarith

private theorem constant_raise_index_unique {p : ℕ} (a : Fin p → ℝ)
    (ha : ∀ i j, a i = a j) (i j : Fin p)
    (hi : UnitaryWeight.RaiseStrict a i) (hj : UnitaryWeight.RaiseStrict a j) : i = j := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · have hh := hj i h; linarith [ha j i]
  · have hh := hi j h; linarith [ha i j]

private theorem constant_lower_index_unique {p : ℕ} (a : Fin p → ℝ)
    (ha : ∀ i j, a i = a j) (i j : Fin p)
    (hi : UnitaryWeight.LowerStrict a i) (hj : UnitaryWeight.LowerStrict a j) : i = j := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · have hh := hi j h; linarith [ha j i]
  · have hh := hj i h; linarith [ha i j]

/-- On two constant rows, the indices of a strict directional shift
are uniquely determined by its direction. -/
theorem unitaryWeight_constant_directionalStrict_unique {p q : ℕ}
    (ζ : UnitaryWeight p q)
    (ht : ∀ i i', ζ.top i = ζ.top i') (hb : ∀ j j', ζ.bottom j = ζ.bottom j')
    (ε : UnitaryDirection) (i i' : Fin p) (j j' : Fin q)
    (h : ζ.DirectionalStrict ε i j) (h' : ζ.DirectionalStrict ε i' j') :
    i = i' ∧ j = j' := by
  cases ε with
  | plus => exact ⟨constant_raise_index_unique ζ.top ht i i' h.1 h'.1,
      constant_lower_index_unique ζ.bottom hb j j' h.2 h'.2⟩
  | minus => exact ⟨constant_lower_index_unique ζ.top ht i i' h.1 h'.1,
      constant_raise_index_unique ζ.bottom hb j j' h.2 h'.2⟩

/-- For a raw half-content rectangle, one direction is safe for every
actual dominant directional type, unless a simple unit-content site occurs. -/
theorem rawRectangle_safe_witness_direction_or_unit_content {n : ℕ}
    (μ : Fin n → ℤ) (hμ : Antitone μ)
    (d : UnitaryBlockDatum (contentLevelIndexSet (signedContent μ) (1 / 2)).card
      (contentLevelIndexSet (signedContent μ) (-(1 / 2))).card)
    (hd : d.IsValid) (k : Fin d.length) (hshape : (d.block k).shape = .rectangle)
    (hlocal : contentLocalTwistedWeight (signedContent μ) (1 / 2) μ = d.lowestWeight) :
    (∃ ε, ∀ i j, (d.lowestWeight.shift ε i j).IsDominantIntegral →
      match ε with
      | .plus =>
        (∀ x, x < contentLevelIndex (signedContent μ) (1 / 2) i →
          μ (contentLevelIndex (signedContent μ) (1 / 2) i) < μ x) ∧
        (∀ x, x < contentNegativeLevelIndex (signedContent μ) (1 / 2) j →
          μ (contentNegativeLevelIndex (signedContent μ) (1 / 2) j) < μ x)
      | .minus =>
        (∀ x, contentLevelIndex (signedContent μ) (1 / 2) i < x →
          μ x < μ (contentLevelIndex (signedContent μ) (1 / 2) i)) ∧
        (∀ x, contentNegativeLevelIndex (signedContent μ) (1 / 2) j < x →
          μ x < μ (contentNegativeLevelIndex (signedContent μ) (1 / 2) j))) ∨
    ∃ x, (signedContent μ x = 1 ∨ signedContent μ x = -1) ∧
      (absoluteSites μ).count (site μ x).natAbs = 1 := by
  rcases rawRectangle_safe_direction_or_unit_content μ hμ d hd k hshape hlocal with
    ⟨ε, i, j, hstrict, hsafe⟩ | hunit
  · obtain ⟨_, hdif⟩ := unitarySingleton_balanced_rows d hd
      (rawContentDatum_length_eq_one μ hμ (1 / 2) (by norm_num) d hd hlocal k) k (Or.inl hshape)
    have htop (u v) : d.lowestWeight.top u = d.lowestWeight.top v := by
      have h₁ := hdif u j; have h₂ := hdif v j; linarith
    have hbottom (u v) : d.lowestWeight.bottom u = d.lowestWeight.bottom v := by
      have h₁ := hdif i u; have h₂ := hdif i v; linarith
    refine Or.inl ⟨ε, ?_⟩
    intro u v hdom
    have hs := unitaryWeight_directionalStrict_of_shift_dominant d.lowestWeight ε u v hdom
    obtain ⟨rfl, rfl⟩ := unitaryWeight_constant_directionalStrict_unique d.lowestWeight
      htop hbottom ε i u j v hstrict hs
    exact hsafe
  · exact Or.inr hunit

end ClassicalFPP.SectionFour
