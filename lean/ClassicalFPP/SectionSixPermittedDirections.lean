import ClassicalFPP.SectionThreeUnitary

/-! The permitted boundary direction for a chain of positive orthogonal sites. -/

noncomputable section
open scoped Classical TensorProduct
open ClassicalFPP.UnitaryBlockDatum ClassicalFPP.UnitaryRows
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace ClassicalFPP.SectionSix
open private ClassicalFPP.UnitaryBlockDatum.above_tie
  ClassicalFPP.UnitaryBlockDatum.inward_free ClassicalFPP.UnitaryBlockDatum.rect_zero
  ClassicalFPP.UnitaryBlockDatum.interior_shape from ClassicalFPP.SectionThreeUnitaryRows

variable {p q : ℕ} {d : UnitaryBlockDatum p q} {s : ℝ}

/-- The unitary contents are the orthogonal contents plus s. The Boolean
true denotes the upper row. A blocked row may be raised but cannot be
lowered into the zero block. -/
structure LowerBoundary (d : UnitaryBlockDatum p q) (s : ℝ) where
  blocked : Bool → Fin d.length → Prop
  first : ∀ r k, blocked r k → k.val = 0
  unique : ∀ r k, blocked r k → ¬ blocked (!r) k
  small : ∀ r k, blocked r k → (d.block k).content ≤ s + 1
  rectangle : ∀ r k, blocked r k → (d.block k).shape = .rectangle →
    (d.block k).content ≤ s + 1 / 2
  inward : ∀ r k, blocked r k → (d.block k).shape ≠ .trapezoid → Fits (d.block k) r

namespace LowerBoundary

variable (W : LowerBoundary d s) (hd : d.IsValid) {ℓ h : ℝ} (gap : d.AvoidsGap ℓ h)
  (room : ∀ r k, W.blocked r k → (d.block k).shape = .rectangle →
    (d.block k).content + 1 / 2 < h)

include hd gap room in
/-- If the allowed direction on a first rectangle is blocked above,
the next centre lies within half a unit and its block is a parallelogram. -/
private theorem first_interior {k : Fin d.length} (r : Bool) (hr : W.blocked r k)
    (lo : ℓ < (d.block k).content) (hi : (d.block k).content < h) :
    ∃ t u, ℓ < (d.block t).content ∧ (d.block t).content < h ∧
      Fits (d.block t) u ∧ d.Free t t u ∧ ¬ W.blocked (!u) t := by
  have shape := ClassicalFPP.UnitaryBlockDatum.interior_shape d hd gap lo hi
  have fit := W.inward r k hr (by
    rcases shape with he | ⟨u, he⟩
    · simp [he]
    cases u <;> simp [he])
  have fst := W.first r k hr
  rcases fit with rect | par
  swap
  · exact ⟨k, r, lo, hi, Or.inr par,
      ClassicalFPP.UnitaryBlockDatum.inward_free d hd par, W.unique r k hr⟩
  by_cases up : d.Above r k
  · have pair := paired_of_fits (hd.1 k) (r := r) (.inl rect)
    refine ⟨k, r, lo, hi, Or.inl rect, ⟨?_, ?_, up, fun j hj ↦ by omega⟩, W.unique r k hr⟩ <;>
      cases r <;> first | exact pair.1 | exact pair.2
  obtain ⟨b, adj, tie⟩ := ClassicalFPP.UnitaryBlockDatum.above_tie d hd up
  have inc := hd.2.1 (show k < b by omega)
  change (d.block k).content < (d.block b).content at inc
  obtain ⟨z, z'⟩ := ClassicalFPP.UnitaryBlockDatum.rect_zero d hd r rect
  have step := d.entry_step r adj
  have hb : (d.block b).content < h := by
    linarith [room r k hr rect, (blockRowImbalance_endpoints _ (hd.1 b) r).1]
  obtain ⟨u, hu⟩ := (ClassicalFPP.UnitaryBlockDatum.interior_shape d hd gap
    (lo.trans inc) hb).resolve_left fun rb ↦ by
      obtain ⟨w, w'⟩ := ClassicalFPP.UnitaryBlockDatum.rect_zero d hd r rb
      linarith
  exact ⟨b, u, lo.trans inc, hb, Or.inr hu,
    ClassicalFPP.UnitaryBlockDatum.inward_free d hd hu, fun bad ↦ by
      have := W.first _ _ bad
      omega⟩

include hd gap room in
theorem interior {k : Fin d.length} (lo : ℓ < (d.block k).content)
    (hi : (d.block k).content < h) :
    ∃ t u, ℓ < (d.block t).content ∧ (d.block t).content < h ∧
      Fits (d.block t) u ∧ d.Free t t u ∧ ¬ W.blocked (!u) t := by
  obtain ⟨t, u, _, lt, th, fit, free⟩ := d.interior_block hd gap lo hi
  by_cases bad : W.blocked (!u) t
  · exact W.first_interior hd gap room (!u) bad lt th
  exact ⟨t, u, lt, th, fit, free, bad⟩

include hd in
theorem lower {k : Fin d.length} (hit : Paired (d.block k)) :
    ∃ r, d.LowerAt k (direction r) ∧ ∀ a, k ≤ a → ¬ W.blocked (!r) a := by
  by_cases bad : ∃ r, W.blocked r k
  · obtain ⟨r, hr⟩ := bad
    refine ⟨r, d.lower_at_first hd hit (W.first r k hr) _, ?_⟩
    intro a ka ha
    have := W.first _ _ ha
    have eq : a = k := by omega
    subst a
    exact W.unique r k hr ha
  obtain ⟨ε, free⟩ := d.some_lower hd hit
  obtain ⟨r, rfl⟩ := exists_direction ε
  refine ⟨r, free, ?_⟩
  intro a ka ha
  have := W.first _ _ ha
  have eq : a = k := by omega
  subst a
  exact bad ⟨_, ha⟩

end LowerBoundary

end ClassicalFPP.SectionSix
