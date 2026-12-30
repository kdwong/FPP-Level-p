import ClassicalFPP.SectionThreeUnitaryLocal

/-! The prescribed lowest type in Theorems 3.1 and 3.2. -/
noncomputable section
open scoped TensorProduct Classical
open ClassicalFPP.UnitaryBlockDatum

namespace ClassicalFPP.UnitarySignatureContext

universe u
variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q}

namespace BoundaryInputs
variable (L : BoundaryInputs F)
include L

/-- The two forms of the exterior assertion use the same maximal interval. -/
theorem prescribed : F.PrescribedExteriorBoundaryStatement := by
  intro d k ε H ℓ h hd hc hn hl hp gap low reach free
  obtain ⟨r, rfl⟩ := exists_direction ε
  obtain ⟨a, b, ka, ab, ha, flat, ok, stop⟩ :=
    d.exterior_interval hd reach (d.strictBelow_of_lower hd r free)
  obtain ⟨i, j, dir, strict, neg⟩ :=
    L.crossing (H := H) hd hc ⟨hn, hl, hp⟩ gap low ab ha (d.flat_tail ka flat) ok stop
  exact ⟨a, b, i, j, ka, ab, ha, d.semispherical_of_flat (ka.trans ab) flat,
    dir, strict, neg⟩

theorem exterior : F.ExteriorBoundaryStatement := by
  rintro d H ℓ h hd hc hn hl hp gap low ⟨k, hk⟩
  obtain ⟨ε, free⟩ := d.some_lower hd (paired_of_reaches hk)
  obtain ⟨a, b, i, j, ka, ab, ha, ⟨_, flat⟩, rest⟩ :=
    L.prescribed d k ε H ℓ h hd hc hn hl hp gap low hk free
  refine ⟨a, b, ε, i, j, ha, ab, ⟨ab, ?_⟩, rest⟩
  cases ε <;> exact fun i j hi hi' hj hj' ↦ flat i j (ka.trans hi) hi' (ka.trans hj) hj'

theorem interior : F.InteriorBoundaryStatement := by
  intro d k H ℓ h hd _ hn hl hp gap lo hi
  obtain ⟨t, r, adj, lt, th, ok, free⟩ := d.interior_block hd gap lo hi
  obtain ⟨i, j, dir, strict, neg⟩ := L.balanced (H := H) hd ⟨hn, hl, hp⟩ ok free
    (d.interior_exponents hd gap lt th)
  refine ⟨t, direction r, i, j, adj, lt, th, ?_, ?_, strict, neg⟩ <;>
    cases r <;> first | exact dir.1 | exact dir.2

theorem rectangle : F.RectangularDirectionsStatement := by
  intro d k H ℓ h hd one shape hn hl hp gap lo hi
  have both (r : Bool) : ∃ i j, F.DirectionalWitness d H (direction r) i j := by
    have ok : Fits (d.block k) r := Or.inl shape
    obtain ⟨i, j, _, _, neg⟩ := L.balanced (H := H) hd ⟨hn, hl, hp⟩ ok
      (d.free_single one (paired_of_fits (hd.1 k) ok) r)
      (d.interior_exponents hd gap lo hi)
    exact ⟨i, j, neg⟩
  exact ⟨both true, both false⟩

theorem inward : F.ParallelogramInwardStatement := by
  intro d k H hd one shape hn hl hp exp
  have ok : Fits (d.block k) false := Or.inr shape
  have free := d.free_single one (paired_of_fits (hd.1 k) ok) false
  have w : AtEnds F d H k k false := by
    rcases d.single_alternatives hd one exp with all | ⟨ℓ, h, gap, low, hit⟩
    · exact L.balanced (H := H) hd ⟨hn, hl, hp⟩ ok free all
    · exact L.crossing (H := H) hd (d.fundamental_single one) ⟨hn, hl, hp⟩ gap low
        le_rfl hit (d.flat_single k false) free (by intro t kt tk; exact (kt.not_ge tk).elim)
  obtain ⟨i, j, _, strict, neg⟩ := w
  exact ⟨i, j, d.single_last one strict.1, d.single_first one strict.2, neg⟩

theorem semispherical : F.SemisphericalDirectionStatement := by
  intro d a b ε H ℓ h hd hc first last semi hn hl hp gap low hit
  have free := d.lower_at_first hd (paired_of_reaches hit) first ε
  obtain ⟨s, t, i, j, _, _, _, _, _, strict, neg⟩ :=
    L.prescribed d a ε H ℓ h hd hc hn hl hp gap low hit free
  refine ⟨i, j, neg, ?_⟩
  cases ε <;> exact d.end_of_constant_row first last semi strict

end BoundaryInputs

theorem theorem32 (L : BoundaryInputs F) : F.Theorem32Statement :=
  ⟨L.inward, L.interior, L.exterior, L.prescribed⟩

theorem UnitaryInputs.fundamental (L : UnitaryInputs F) : F.FundamentalGapStatement := by
  rintro d H ℓ h hd hc hn hl hp ⟨width, left, right, avoid⟩
  have gap : d.AvoidsGap ℓ h := ⟨width, avoid⟩
  rcases d.center_cases hd hc width with ⟨k, lo, hi⟩ | low | high
  · obtain ⟨_, ε, i, j, _, _, _, _, _, _, neg⟩ :=
      L.interior d k H ℓ h hd hc hn hl hp gap lo hi
    exact ⟨ε, i, j, neg⟩
  · obtain ⟨_, _, ε, i, j, _, _, _, _, _, neg⟩ :=
      L.exterior d H ℓ h hd hc hn hl hp gap low (d.reaches_of_mem hd width low right)
    exact ⟨ε, i, j, neg⟩
  · obtain ⟨H', ⟨hn', hl', hp'⟩, dual⟩ := L.duality d hd H ⟨hn, hl, hp⟩
    obtain ⟨valid, chain, gap', low', mem⟩ := d.dual_gap hd hc gap high left
    obtain ⟨_, _, ε, i, j, _, _, _, _, strict, neg⟩ :=
      L.exterior d.dual H' (-h) (-ℓ) valid chain hn' hl' hp' gap' low'
        (d.dual.reaches_of_mem valid gap'.1 low' mem)
    refine ⟨opposite ε, i.rev, j.rev, ?_, ?_⟩
    · let μ := d.lowestWeight.shift (opposite ε) i.rev j.rev
      have dualNeg : F.NegativeOn d.dual H' (contragredient μ) := by
        unfold μ
        rw [dual_shift, ← d.dual_lowest, opposite_opposite, Fin.rev_rev, Fin.rev_rev]
        exact neg.1
      obtain ⟨hτ, v, hv, lt⟩ := dualNeg
      obtain ⟨hμ, w, hw, eq⟩ := dual μ hτ v hv
      exact ⟨hμ, w, hw, eq.trans_lt lt⟩
    · exact L.pieri _ hd.2.2.2.2.2.2 _ _ _ (d.strict_of_dual strict)

theorem theorem31 (L : UnitaryInputs F) : F.Theorem31Statement := by
  refine ⟨L.fundamental, L.rectangle, L.semispherical, ?_⟩
  intro d k hd hk
  rw [L.selection d k hd hk, L.orientations d k hd hk]
  exact forall_congr' fun i ↦ (lt_iff_le_and_ne.trans
    (and_iff_right ((hd.1 k).2.2.2 i))).trans ne_comm

end ClassicalFPP.UnitarySignatureContext

namespace ClassicalFPP

universe u
variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g] {p q : ℕ} {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation]

/-- Theorem 3.1 for the standard matrix realization. -/
theorem standardUnitaryTheorem31
    (L : ∀ (F : UnitarySignatureContext P p q) (C : UnitaryMatrixCoordinates F),
      C.IsStandard → F.UnitaryInputs) :
    StandardUnitaryTheorem31Statement (p := p) (q := q) P :=
  fun F C h ↦ UnitarySignatureContext.theorem31 (L F C h)

/-- Theorem 3.2 uses neither reversal nor contragredient duality. -/
theorem standardUnitaryTheorem32
    (L : ∀ (F : UnitarySignatureContext P p q) (C : UnitaryMatrixCoordinates F),
      C.IsStandard → F.BoundaryInputs) :
    StandardUnitaryTheorem32Statement (p := p) (q := q) P :=
  fun F C h ↦ UnitarySignatureContext.theorem32 (L F C h)

end ClassicalFPP
