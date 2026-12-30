import ClassicalFPP.SectionFiveUnitaryIntervals
import AlgebraicFPP.UnitaryBoundaryTheorem
import AlgebraicFPP.UnitaryStandardDuality

/-! Both boundary inequalities for an arbitrary standard unitary realization.
Only the terminal content of the selected interval is bounded from above. -/

noncomputable section
open scoped TensorProduct Classical
open ClassicalFPP.UnitaryBlockDatum ClassicalFPP.UnitaryRows
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ClassicalFPP.UnitarySignatureContext
open private ClassicalFPP.UnitaryBlockDatum.dual_mem from ClassicalFPP.SectionThreeUnitaryGaps

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  (std : C.IsStandard)
  {d : UnitaryBlockDatum p q} (hd : d.IsValid)
  {H : (F.representation d).InvariantHermitianForm F.conjugation}
  (norm : F.Normalized d H) {ℓ h : ℝ} (gap : d.AvoidsGap ℓ h)
open UnitaryMatrixCoordinates

include std hd norm gap in
/-- A constant row cannot extend across a gap between consecutive centres. -/
private theorem standard_at_boundary (outside : ∀ i, (d.block i).content ≤ ℓ ∨ h ≤ (d.block i).content)
    (k : Fin d.length) (low : (d.block k).content ≤ ℓ) (reach : d.Reaches k h) :
    ∃ a b ε i j, k ≤ a ∧ (d.block b).content ≤ ℓ ∧ d.IsChainDirection a b ε i j ∧
      d.lowestWeight.DirectionalStrict ε i j ∧ F.NegativeOn d H (d.lowestWeight.shift ε i j) := by
  obtain ⟨ε, free⟩ := d.some_lower hd (paired_of_reaches reach)
  obtain ⟨r, rfl⟩ := exists_direction ε
  obtain ⟨a, b, ka, ab, ha, flat, ok, stop⟩ :=
    d.exterior_interval hd reach (d.strictBelow_of_lower hd r free)
  have step (i j : Fin d.length) (ki : k ≤ i) (jb : j ≤ b) (adj : i.val + 1 = j.val) :
      (d.block j).content - (d.block i).content ≤ 1 := by
    have ij : i ≤ j := by omega
    linarith [flat i ki (ij.trans jb), flat j (ki.trans ij) jb, d.entry_step r adj,
      (blockRowImbalance_endpoints _ (hd.1 j) r).1, (blockRowImbalance_endpoints _ (hd.1 i) r).2]
  have le (j : Fin d.length) (kj : k ≤ j) (jb : j ≤ b) : (d.block j).content ≤ ℓ := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      rcases kj.eq_or_lt with rfl | lt
      · exact low
      let i : Fin d.length := ⟨j.val - 1, by omega⟩
      have adj : i.val + 1 = j.val := by dsimp [i]; omega
      have ki : k ≤ i := by omega
      exact (outside j).resolve_right fun ge ↦ by
        linarith [gap.1, step i j ki jb adj, ih i (by omega) ki (by omega)]
  have hb := le b (ka.trans ab) le_rfl
  obtain ⟨i,j,ends,strict,neg⟩ :=
    crossing_at_ends std hd norm.2.2 gap hb ab ha (d.flat_tail ka flat) ok stop
  exact ⟨a,b,_,i,j,ka,hb,ends,strict,neg.1⟩

include std hd norm gap in
/-- Both signs of the split coordinate are controlled at the given lowest
type. The contragredient exchanges the two endpoints of the interval. -/
theorem two_sided_boundary_of_standard (u : ℝ) (uh : u < h)
    (safe : ∀ k, Paired (d.block k) → (d.block k).content ≤ u → (d.block k).content ≤ ℓ)
    (excl : ∀ ε i j, F.NegativeOn d H (d.lowestWeight.shift ε i j) →
      (d.block (if ε = .plus then d.bottomBlock j else d.topBlock i)).content ≤ u)
    (k : Fin d.length) (l : d.Pairs k) :
    ((u < (d.block k).content → (d.block k).content < h →
      (d.block k).content + (d.block k).exponent l ≤ ℓ) ∧
     (h ≤ (d.block k).content → h ≤ (d.block k).content - (d.block k).exponent l)) := by
  have outside (i) : (d.block i).content ≤ ℓ ∨ h ≤ (d.block i).content := by
    by_contra! bad
    obtain ⟨t, r, _, lo, hi, shape, free⟩ := d.interior_block hd gap bad.1 bad.2
    obtain ⟨a,b,dir,_,neg⟩ := balanced_at_ends std hd norm.2.2 shape free
      (d.interior_exponents hd gap lo hi)
    have ht := excl (direction r) a b neg.1
    have e : (if direction r = .plus then d.bottomBlock b else d.topBlock a) = t := by
      cases r <;> first | exact dir.1 | exact dir.2
    rw [e] at ht
    exact lo.not_ge (safe t (paired_of_fits (hd.1 t) shape) ht)
  constructor
  · intro hu hk
    refine (gap.2 _ ⟨k, .inl ⟨l, .inl rfl⟩⟩).resolve_right fun hit ↦ ?_
    obtain ⟨a, b, ε, i, j, ka, _, ends, _, neg⟩ :=
      standard_at_boundary std hd norm gap outside k ((outside k).resolve_right hk.not_ge) ⟨l, hit⟩
    have e : (if ε = .plus then d.bottomBlock j else d.topBlock i) = a := by
      cases ε
      · exact ends.2
      · exact ends.1
    exact (hu.trans_le (hd.2.1.monotone ka)).not_ge (e ▸ excl _ _ _ neg)
  intro high
  refine (gap.2 _ ⟨k, .inl ⟨l, .inr rfl⟩⟩).resolve_left fun hit ↦ ?_
  obtain ⟨H', norm', dual⟩ := dual_forms_of_standard std d hd H norm
  have gap' : d.dual.AvoidsGap (-h) (-ℓ) := by
    refine ⟨by linarith [gap.1], fun x hx ↦ ?_⟩
    rcases gap.2 _ ((ClassicalFPP.UnitaryBlockDatum.dual_mem d x).mp hx) with le | ge
    · exact .inr (by linarith)
    · exact .inl (by linarith)
  have outside' (j : Fin d.length) :
      (d.dual.block j).content ≤ -h ∨ -ℓ ≤ (d.dual.block j).content := by
    rw [d.dual_content j]
    exact (outside j.rev).symm.imp neg_le_neg neg_le_neg
  have reach : d.dual.Reaches k.rev (-ℓ) := by
    unfold UnitaryBlockDatum.Reaches
    rw [d.dual_content, Fin.rev_rev]
    change ∃ i, -ℓ ≤ -(d.block k).content + (d.block k.rev.rev).exponent i
    rw [Fin.rev_rev]
    exact ⟨l, by linarith⟩
  obtain ⟨a, b, ε, i, j, _, hb, ends, strict, neg⟩ :=
    standard_at_boundary std (d.dual_valid hd) norm' gap' outside' k.rev
      (by rw [d.dual_content, Fin.rev_rev]; exact neg_le_neg high) reach
  let μ := d.lowestWeight.shift (opposite ε) i.rev j.rev
  have dn : F.NegativeOn d.dual H' (contragredient μ) := by
    unfold μ
    rw [dual_shift, ← d.dual_lowest, opposite_opposite, Fin.rev_rev, Fin.rev_rev]
    exact neg
  obtain ⟨hτ, v, hv, lt⟩ := dn
  obtain ⟨hμ, w, hw, eq⟩ := dual μ hτ v hv
  have he := excl (opposite ε) i.rev j.rev
    ⟨hμ, w, hw, eq.trans_lt lt⟩
  have e : (if opposite ε = .plus then d.bottomBlock j.rev else d.topBlock i.rev) = b.rev := by
    cases ε
    · exact Fin.rev_eq_iff.mp ends.1
    · exact Fin.rev_eq_iff.mp ends.2
  rw [e] at he
  exact uh.not_ge ((neg_le_neg_iff.mp ((d.dual_content b).symm.trans_le hb)).trans he)

end ClassicalFPP.UnitarySignatureContext
