import ClassicalFPP.SectionSevenDatum
import ClassicalFPP.SectionSevenInward

/-! Lemma 7.3. The existence of a moving plane and the dominance of the
selected increase in the ambient compact rows. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SectionSix
open ClassicalFPP.SectionFive (minusculeShift)
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace ClassicalFPP.SectionSeven

variable {a b : ℕ} {α : Weight a} {β : Weight b} {v : FullIndex a b 0 1 → ℝ}
  {h : ℝ} {C : Cut α β} {x : Fin (rank α β) → ℝ}

/-- Each negative coordinate belongs to its own unitary block.
Under positivity any directional witness there would have to lower
an obstructed row. -/
def NegativeBlocks (C : Cut α β) (v : FullIndex a b 0 1 → ℝ) : Prop :=
  ∀ i, v i < 0 → ∃ (T : Chain α β 0 1 v) (k : Fin T.d.length), T.At i k ∧ T.Obstructed C

/-- The chosen occurrence is the first of its degree, is itself moving,
and has a free increase in the whole even row. -/
structure Selected (C : Cut α β) (x : Fin (rank α β) → ℝ) (h : ℝ)
    (j : Fin (rank α β)) : Prop extends FirstDegree C.degree x h j where
  moves : j ∈ moving C.degree x h
  free : RaiseFree α (tailIndex C.size j)

theorem Selected.neighbors {j : Fin (rank α β)} (S : Selected C x h j) :
    Neighbor 0 α (minusculeShift α (.inl (tailIndex C.size j))) ∧
    Neighbor 1 β (fun k ↦ (β k : ℤ)) :=
  ⟨raise_neighbor S.free C.even, .inr ⟨rfl, rfl⟩⟩

namespace Parameters
variable (P : Parameters C v x) (E : Exceptional (contents α β 0 1) v h)
    (bad : NegativeBlocks C v) (good : ¬ IntegralDatum.Separated (contents α β 0 1) v)
include P E bad

include good in
theorem exists_moving : (moving C.degree x h).Nonempty := by
  by_contra none
  have noTwo (j : Fin (rank α β)) (hj : C.degree j = 2) : False :=
    none ⟨j, (P.planes E).half_moves hj⟩
  have : Nonempty (FullIndex a b 0 1) := ⟨E.attained.choose⟩
  apply good
  apply IntegralDatum.separated_of_positive E.positive
  intro i
  by_contra! le
  have hn : v i < 0 := by
    have ht := E.lower i
    rw [abs_of_nonpos le] at ht
    linarith [E.short]
  obtain ⟨T, k, hi, excl⟩ := bad i hn
  obtain ⟨pair, hit⟩ := T.negative E hi hn
  obtain ⟨j, hj⟩ := T.bottom_present pair.2
  have hh := (T.crossing_odd E excl (T.high_of_no_two E C noTwo) hit j hj).1
  apply none
  apply P.move_of_negative E _ hn
  refine ⟨_, C.half_retained hh, ?_⟩
  rw [← odd_content, T.rows.bottom_content, hj, hi.1]

/-- The upper boundary in Lemma 7.3. If the first degree is larger
than two, the reflected prescribed-direction argument applies to both
possible upper sites. If it is two, use the interior balanced block. -/
theorem free {j : Fin (rank α β)} (J : FirstDegree C.degree x h j) :
    RaiseFree α (tailIndex C.size j) := by
  by_contra blocked
  obtain ⟨z, hz, raise⟩ := C.upper_odd J.first blocked
  obtain ⟨l, hl, he⟩ := J.occurs
  obtain ⟨i, hi, hv⟩ := P.lower l
  have hn : v i < 0 := by linarith [(mem_moving l).mp hl, E.short]
  obtain ⟨T, k, hk, excl⟩ := bad i hn
  obtain ⟨pair, hit⟩ := T.negative E hk hn
  have eq : centre (C.degree j) = (T.d.block k).content - T.s := by
    rw [← he, ← hi, hk.1]
  obtain ⟨t, ht, rfl⟩ := T.bottom_lift pair.2 z (hz.trans eq)
  by_cases h₂ : C.degree j = 2
  · norm_num [centre, h₂] at eq
    exact T.interior_forbidden E excl (by linarith [E.short]) ht raise
  have noTwo (l : Fin (rank α β)) (hl : C.degree l = 2) : False := by
    have := J.least l ((P.planes E).half_moves hl)
    have := (C.degrees j).1
    omega
  exact (T.crossing_odd E excl (T.high_of_no_two E C noTwo) hit t ht).2 raise

include good in
/-- Lemma 7.3 including the equal-degree permutation used in the
concluding proof of Theorem 1.1. -/
theorem normal : ∃ (x' : Fin (rank α β) → ℝ) (j : Fin (rank α β)),
    Parameters C v x' ∧ Planes (multiplicity α β) C.degree x' h ∧ Selected C x' h j := by
  obtain ⟨j, hj⟩ := (P.planes E).choose (P.exists_moving E bad good)
  obtain ⟨e, he, _, moves, first⟩ := hj.permute
  exact ⟨x ∘ e, j, P.permute e he, (P.planes E).permute e he,
    first, moves, P.free E bad hj⟩

end Parameters
end ClassicalFPP.SectionSeven
