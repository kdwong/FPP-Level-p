import ClassicalFPP.SectionThreeUnitaryGaps
import ClassicalFPP.SectionThreeUnitaryRay
import ClassicalFPP.UnitaryBlockCharacters

/-! The local calculations and the external results used in Theorems 3.1 and 3.2.
References to Wong are to arXiv:2210.08684. Page numbers refer to that version. -/
noncomputable section
open CategoryTheory Matrix
open scoped TensorProduct Classical
open ClassicalFPP.UnitaryRows

namespace ClassicalFPP.UnitaryBlockDatum

variable {p q : ℕ} (d : UnitaryBlockDatum p q)
abbrev Pairs (a : Fin d.length) := Fin (min (d.block a).topSize (d.block a).bottomSize)

/-- A nonempty set of the largest split exponents, all on block a.
The comparison is in split coordinates, before the deformation. -/
def Initial (a b : Fin d.length) (S : Finset (d.Pairs a)) : Prop :=
  S.Nonempty ∧ ∀ i ∈ S, 0 < (d.block a).exponent i ∧
    ∀ k, a ≤ k → k ≤ b → ∀ j : d.Pairs k,
      (k = a → j.val ∉ S.image Fin.val) → (d.block k).exponent j < (d.block a).exponent i

/-- Half the number of unmatched axes is κ. The local raised entry at
the largest content is A. In the sphere action the first transition has
constant term (n−m)/2 with n = 2κ+1 and m = 2(c_a−A). -/
def sphere (a b : Fin d.length) (r : Bool) : ℝ :=
  let J := Finset.univ.filter fun j ↦ a ≤ j ∧ j < b
  let δ := fun j ↦ blockRowImbalance r (d.block j)
  let κ := |δ b| + ∑ j ∈ J, |δ j|
  let A := (d.block b).content + blockRowOrientation r (d.block b) + ∑ j ∈ J, δ j
  (2*κ + 1 - 2*((d.block a).content - A)) / 2

private theorem sphere_eq (hd : d.IsValid) {a b : Fin d.length} {r : Bool}
    (flat : d.Flat a b r) :
    d.sphere a b r = (d.block b).content - (d.block a).content + 1/2 +
      |blockRowImbalance r (d.block b)| + blockRowOrientation r (d.block b) := by
  let J := Finset.univ.filter fun j ↦ a ≤ j ∧ j < b
  let δ := fun j ↦ blockRowImbalance r (d.block j)
  have eq : (∑ j ∈ J, |δ j|) = -(∑ j ∈ J, δ j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ abs_of_nonpos ?_
    obtain ⟨aj, jb⟩ := (Finset.mem_filter.mp hj).2
    have sz := d.flat_sizes hd (aj.trans_lt jb) flat j aj jb.le
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.cast_le.mpr sz)) (by norm_num)
  unfold sphere
  dsimp only
  dsimp only [J, δ] at eq
  rw [eq]
  ring

private theorem ends (B : UnitaryBlock) (h : B.IsValid) (r : Bool) :
    0 ≤ 1/2 + |blockRowImbalance r B| + blockRowOrientation r B ∧
    1/2 + |blockRowImbalance r B| + blockRowOrientation r B ≤ 1 := by
  have e := blockRowImbalance_endpoints B h r
  have f := blockRowImbalance_endpoints B h (!r)
  have neg : blockRowImbalance (!r) B = -blockRowImbalance r B ∧
      blockRowOrientation (!r) B = -blockRowOrientation r B := by
    cases r <;> simp [blockRowImbalance, blockRowOrientation] <;> ring
  rcases le_total 0 (blockRowImbalance r B) with pos | neg'
  · rw [abs_of_nonneg pos]
    constructor <;> linarith
  · rw [abs_of_nonpos neg']
    constructor <;> linarith

/-- A lowest scalar 1 and the neighbouring scalar (z−x)/(z+x).
We check the two linear factors separately. -/
def Regular (z x : ℝ) := z + x ≠ 0 ∧ z - x ≠ 0

private theorem regular {z x : ℝ} (hz : 0 ≤ z) (lt : z < x) : Regular z x :=
  ⟨by linarith, by linarith⟩

/-- At angular weight (2c,2γ) the possible highest weights are
(2c+j,2γ−j). The entries u,v on the moving pair satisfy the two
lower bounds from the defining and dual defining representations. -/
def Exchange (a : Fin d.length) (r : Bool) (c s : ℝ) : Prop :=
  ∀ (j : ℕ) (u v : ℝ), d.entry r a ≤ u → d.entry (!r) a - 1 ≤ v →
    u + v = 2 * (d.block a).content - j →
    ∀ n : ℕ, 1 ≤ n → n ≤ j → Regular (c - (d.block a).content + n) s

private theorem exchange {a : Fin d.length} {r : Bool} {c s : ℝ}
    (le : (d.block a).content ≤ c) (lt : 1 + (c - (d.block a).content) < s) :
    d.Exchange a r c s := by
  intro j u v hu hv eq n hn nj
  have one : (j : ℝ) ≤ 1 := by linarith [d.entry_sum r a]
  have n1 : n = 1 := by
    have : j ≤ 1 := by exact_mod_cast one
    omega
  rw [n1, Nat.cast_one]
  exact regular (by linarith) (by linarith)

/-- The sign change, moving exchanges and exchanges with stationary
pairs in the two orders, respectively. -/
def RankOneTests (a b : Fin d.length) (r : Bool) (S : Finset (d.Pairs a)) (t : Ray) : Prop :=
  ∀ i ∈ S, let x := (d.block a).exponent i + t.val
    Regular (d.sphere a b r) x ∧
    (∀ j ∈ S, d.Exchange a r (d.block a).content (x + ((d.block a).exponent j + t.val))) ∧
    ∀ k, a ≤ k → k ≤ b → ∀ j : d.Pairs k, (k = a → j.val ∉ S.image Fin.val) →
      d.Exchange a r (d.block k).content (x - (d.block k).exponent j) ∧
      d.Exchange a r (d.block k).content (x + (d.block k).exponent j)

/-- For a rectangle either row is possible. For a parallelogram the inward
sphere parameter is zero. No outward scalar is needed at x = 1. -/
theorem all_pairs (hd : d.IsValid) {a : Fin d.length} {r : Bool}
    (shape : Fits (d.block a) r) (large : ∀ i, 1/2 < (d.block a).exponent i) :
    d.Initial a a Finset.univ ∧ ∀ t, d.RankOneTests a a r Finset.univ t := by
  have absurd_pair (k : Fin d.length) (ak : a ≤ k) (ka : k ≤ a) (j : d.Pairs k)
      (out : k = a → j.val ∉ (Finset.univ : Finset (d.Pairs a)).image Fin.val) : False := by
    obtain rfl := le_antisymm ka ak
    exact out rfl (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have sphere : 0 ≤ d.sphere a a r ∧ d.sphere a a r ≤ 1/2 := by
    rw [d.sphere_eq hd (d.flat_single a r)]
    have size := (hd.1 a).2.1
    cases r <;> simp only [Fits, Bool.false_eq_true, if_false, if_true] at shape <;>
      rcases shape with h | h <;>
      simp only [h] at size <;>
      norm_num [blockRowImbalance, blockRowOrientation, blockRowSize,
        UnitaryBlock.orientationOffset, h, size]
  have pos := paired_of_fits (hd.1 a) shape
  refine ⟨⟨⟨⟨0, lt_min pos.1 pos.2⟩, Finset.mem_univ _⟩, fun i _ ↦
    ⟨by linarith [large i], fun k ak ka j out ↦ (absurd_pair k ak ka j out).elim⟩⟩, ?_⟩
  intro t i _
  have ht : 0 ≤ t.val := t.property
  refine ⟨regular sphere.1 (by linarith [large i]), fun j _ ↦
    d.exchange le_rfl (by linarith [large i, large j]), ?_⟩
  exact fun k ak ka j out ↦ (absurd_pair k ak ka j out).elim

/-- Choose exactly the entries crossing h. Stationary pairs in larger
blocks contribute their own content differences to the exchange bound. -/
theorem moving_pairs_on (hd : d.IsValid) {ℓ h : ℝ} (gap : d.AvoidsGap ℓ h)
    {a b : Fin d.length} (low : (d.block b).content ≤ ℓ) (ab : a ≤ b) (r : Bool)
    (flat : d.Flat a b r) (reach : d.Reaches a h)
    (stop : ∀ k, a < k → k ≤ b → ¬d.Reaches k h) :
    ∃ S, d.Initial a b S ∧ ∀ t, d.RankOneTests a b r S t := by
  have ha : (d.block a).content ≤ ℓ := (hd.2.1.monotone ab).trans low
  let S := Finset.univ.filter fun i ↦ h ≤ (d.block a).content + (d.block a).exponent i
  have large (i) (hi : i ∈ S) : h ≤ (d.block a).content + (d.block a).exponent i :=
    (Finset.mem_filter.mp hi).2
  have small (k) (ak : a ≤ k) (kb : k ≤ b) (j : d.Pairs k)
      (outside : k = a → j.val ∉ S.image Fin.val) :
      (d.block k).content + (d.block k).exponent j ≤ ℓ := by
    refine (gap.2 _ ⟨k, Or.inl ⟨j, Or.inl rfl⟩⟩).resolve_right fun e ↦ ?_
    rcases ak.eq_or_lt with eq | lt
    · subst k
      exact outside rfl (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩))
    · exact stop k lt kb ⟨j, e⟩
  refine ⟨S, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨i, hi⟩ := reach
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  · intro i hi
    refine ⟨by linarith [large i hi, ha, gap.1], ?_⟩
    intro k ak kb j hj
    have mono : (d.block a).content ≤ (d.block k).content := hd.2.1.monotone ak
    linarith [large i hi, small k ak kb j hj, gap.1]
  · intro t i hi
    have pos : 0 ≤ t.val := t.property
    have big := large i hi
    have mono (k) (ak : a ≤ k) : (d.block a).content ≤ (d.block k).content :=
      hd.2.1.monotone ak
    refine ⟨?_, fun j hj ↦ d.exchange le_rfl (by linarith [large j hj, gap.1, ha]), ?_⟩
    · rw [d.sphere_eq hd flat]
      have e := ends _ (hd.1 b) r
      exact regular (by linarith [mono b ab]) (by linarith [low, gap.1])
    · intro k ak kb j hj
      constructor <;> apply d.exchange (mono k ak) <;>
        linarith [small k ak kb j hj, gap.1, (hd.1 k).2.2.2 j]

theorem moving_pairs (hd : d.IsValid) {ℓ h : ℝ} (gap : d.AvoidsGap ℓ h)
    (low : ∀ k, (d.block k).content ≤ ℓ) {a b : Fin d.length} (ab : a ≤ b) (r : Bool)
    (flat : d.Flat a b r) (reach : d.Reaches a h)
    (stop : ∀ k, a < k → k ≤ b → ¬d.Reaches k h) :
    ∃ S, d.Initial a b S ∧ ∀ t, d.RankOneTests a b r S t :=
  d.moving_pairs_on hd gap (low b) ab r flat reach stop

/-- Compact realization on an interval. The chosen moving pair i is
placed first in the raised row and last in the lowered row. The entries
of the weight basis and the angular characters are written after undoing
the constant translations on the two rows. -/
structure TerminalActions (a b : Fin d.length) (r : Bool) (S : Finset (d.Pairs a))
    (i : d.Pairs a) (Q : LocalForm) extends CompactRay Q where
  m : ℕ
  weight : Fin m → (k : Fin d.length) → d.Pairs k → ℝ
  φ : Fin m → ℂ
  /-- Evaluation at 1 in compact Frobenius reciprocity. -/
  frobenius : φ ≠ 0
  angular : ∀ v, φ v ≠ 0 → ∀ k, a ≤ k → k ≤ b → ∀ j,
    d.entry r a + weight v k j = 2 * (d.block k).content
  D : ℕ
  tensor : Matrix (d.Pairs a) (d.Pairs a) ℂ → Fin m → (Fin D → ℂ)
  project : Module.End ℂ (Fin D → ℂ)
  /-- Projection onto the Cartan component fixes a tensor of highest vectors. -/
  cartan : ∀ v, (∀ k, a ≤ k → k ≤ b → ∀ j, weight v k j = d.entry (!r) k) →
    project (tensor (Matrix.single i i 1) v) = tensor (Matrix.single i i 1) v
  source : (Fin D → ℂ) →ₗ[ℂ] (Fin n → ℂ)
  target : (Fin D → ℂ) →ₗ[ℂ] (Fin n → ℂ)
  slope : (Fin D → ℂ) →ₗ[ℂ] (Fin n → ℂ)
  intertwine : ∀ t z, A t *ᵥ (source z + (t.val : ℂ) • slope z) =
    target z - (t.val : ℂ) • slope z
  evaluation : (Fin n → ℂ) →ₗ[ℂ] ℂ
  coefficient : (Fin D → ℂ) →ₗ[ℂ] ℂ
  natural : ∀ z, evaluation (slope z) = coefficient (project z)
  /-- The unprojected compact action. Each split differential is 2 on
  a moving pair and its split component on the matrix Y is Yⱼⱼ/2. -/
  differential : ∀ Y v, coefficient (tensor Y v) = (∑ j ∈ S, 2 * (Y j j / 2)) * φ v
  /-- Compact restriction and the rank-one scalar formulas. See Barbasch,
  §§2.5–2.7, Garrett, §2, Howe–Tan, (4.4)–(4.6), (4.18) and Lemma 4.1. -/
  factors : ∀ t, d.RankOneTests a b r S t → (complementary t).det ≠ 0

theorem TerminalActions.negative {d : UnitaryBlockDatum p q} {a b : Fin d.length} {r : Bool}
    {S : Finset (d.Pairs a)} {i : d.Pairs a} {Q : LocalForm}
    (R : d.TerminalActions a b r S i Q) (hi : i ∈ S) (flat : d.Flat a b r)
    (tests : ∀ t, d.RankOneTests a b r S t) : Q.HasNegative := by
  obtain ⟨v, hv⟩ := Function.ne_iff.mp R.frobenius
  change R.φ v ≠ 0 at hv
  let z := R.tensor (Matrix.single i i 1) v
  have hz : R.project z = z := R.cartan v fun k ak kb j ↦ by
    linarith [R.angular v hv k ak kb j, flat k ak kb, d.entry_sum r k]
  refine R.toCompactRay.negative (fun t ↦ R.factors t (tests t))
    (R.source z) (R.target z) (R.slope z) ?_ (fun t ↦ R.intertwine t z)
  intro h
  have e := R.natural z
  rw [h, map_zero, hz] at e
  unfold z at e
  rw [R.differential, Finset.sum_eq_single_of_mem i hi (fun j _ hji ↦ by simp [hji.symm])] at e
  apply hv
  simpa using e.symm

end ClassicalFPP.UnitaryBlockDatum

namespace ClassicalFPP.UnitarySignatureContext
open UnitaryBlockDatum

universe u
variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] {p q : ℕ}
  (F : UnitarySignatureContext P p q)

def Normalized (d : UnitaryBlockDatum p q)
    (H : (F.representation d).InvariantHermitianForm F.conjugation) : Prop :=
  H.toForm.Nondegenerate ∧ F.IsLowest d d.lowestWeight ∧ F.PositiveOn d H d.lowestWeight

def AtEnds (d : UnitaryBlockDatum p q)
    (H : (F.representation d).InvariantHermitianForm F.conjugation)
    (a b : Fin d.length) (r : Bool) : Prop :=
  ∃ i j, d.IsChainDirection a b (direction r) i j ∧
    d.lowestWeight.DirectionalStrict (direction r) i j ∧ F.DirectionalWitness d H (direction r) i j

/-- Q a b r is the normalized form of the selected interval factor on
the type raising the first coordinate of row r and lowering the last
of the other. Both endpoints are in increasing order of content. -/
structure IntervalResults (d : UnitaryBlockDatum p q)
    (Q : Fin d.length → Fin d.length → Bool → LocalForm) : Prop where
  /-- Theorem 2.3, applied with lowest spectator types. The change by
  2ρ(u ∩ p) cancels in the weight difference. -/
  bottom : ∀ H, F.Normalized d H → ∀ a b r, a ≤ b → ∀ i j,
    d.IsChainDirection a b (direction r) i j →
    d.lowestWeight.DirectionalStrict (direction r) i j →
    ∀ v, let τ := d.lowestWeight.shift (direction r) i j
      ∃ hτ, ∃ w ∈ F.weightSpace d τ hτ, (H.toForm w w).re = matrixRealQuadratic (Q a b r).gram v
  /-- SRV, Proposition 4.2 and Theorem 4.3, and Wong, proof of Theorem 5.8,
  pp. 23–25. Use its Levi factorization on the compact picture with the
  fixed tempered summand of Chapter 2. See also Adams–van Leeuwen–Trapa–Vogan,
  Propositions 10.4 and 14.2 and the paragraph preceding 14.2. -/
  induction : ∀ a b r, a ≤ b → (a = b ∨ d.IsFundamental) → d.Flat a b r →
    (a = b ∨ ∀ k, a ≤ k → k ≤ b → blockRowSize (!r) (d.block k) ≤ blockRowSize r (d.block k)) →
    ∀ S, d.Initial a b S → ∀ i ∈ S, Nonempty (d.TerminalActions a b r S i (Q a b r))

/-- The only external inputs needed for the boundary witnesses. -/
structure BoundaryInputs : Prop where
  /-- Pieri for the defining and dual defining representations, applied
  in the two compact factors (Okada, Proposition 2.1, r = 1, and duality). -/
  pieri : ∀ μ : UnitaryWeight p q, μ.IsDominantIntegral → ∀ ε i j,
    μ.DirectionalStrict ε i j → F.IsDirectionalNeighbor μ (μ.shift ε i j) ε
  intervals : ∀ d : UnitaryBlockDatum p q, d.IsValid → ∃ Q, F.IntervalResults d Q

/-- Additional external results for the fundamental gap and reversal. -/
structure UnitaryInputs : Prop extends F.BoundaryInputs where
  /-- Lowest-type selection, Wong, Theorem 2.1, Proposition 4.5 and Definition 4.7. -/
  selection : ∀ (d : UnitaryBlockDatum p q) k, d.IsValid → (d.block k).IsParallelogram →
    (Nonempty (F.representation d ≅ F.representation (d.reversed k)) ↔
      F.IsLowest d (d.reversed k).lowestWeight)
  /-- The R-group computation in Wong, Example 4.9, p. 14. -/
  orientations : ∀ (d : UnitaryBlockDatum p q) k, d.IsValid → (d.block k).IsParallelogram →
    (F.IsLowest d (d.reversed k).lowestWeight ↔ ∀ i, 0 < (d.block k).exponent i)
  /-- Contragredient duality on finite compact isotypic spaces, with
  parameters as in Wong, Definition 4.7 and the symmetry of Cases (b),(b′)
  on p. 17. -/
  duality : ∀ d : UnitaryBlockDatum p q, d.IsValid → ∀ H, F.Normalized d H →
    ∃ H', F.Normalized d.dual H' ∧
      ∀ μ h v, v ∈ F.weightSpace d.dual (contragredient μ) h →
        ∃ hμ, ∃ w ∈ F.weightSpace d μ hμ, (H.toForm w w).re = (H'.toForm v v).re

namespace BoundaryInputs
variable {F} (L : BoundaryInputs F) {d : UnitaryBlockDatum p q}
  {H : (F.representation d).InvariantHermitianForm F.conjugation}
  {a b : Fin d.length} {r : Bool}

include L

private theorem transfer (hd : d.IsValid) (norm : F.Normalized d H) (ab : a ≤ b)
    (chain : a = b ∨ d.IsFundamental) (flat : d.Flat a b r) (free : d.Free a b r)
    {S : Finset (d.Pairs a)} (init : d.Initial a b S)
    (tests : ∀ t, d.RankOneTests a b r S t) : F.AtEnds d H a b r := by
  obtain ⟨Q, I⟩ := L.intervals d hd
  obtain ⟨m, hm⟩ := init.1
  obtain ⟨R⟩ := I.induction a b r ab chain flat
    (ab.eq_or_lt.imp_right fun lt ↦ d.flat_sizes hd lt flat) S init m hm
  obtain ⟨v, hv⟩ := R.negative hm flat tests
  obtain ⟨i, j, ends, strict⟩ := d.coordinates hd free
  obtain ⟨hτ, w, hw, eq⟩ := I.bottom H norm a b r ab i j ends strict v
  exact ⟨i, j, ends, strict, ⟨hτ, w, hw, eq.trans_lt hv⟩, L.pieri _ hd.2.2.2.2.2.2 _ i j strict⟩

theorem balanced (hd : d.IsValid) (norm : F.Normalized d H)
    (shape : Fits (d.block a) r) (free : d.Free a a r)
    (large : ∀ i, 1/2 < (d.block a).exponent i) : F.AtEnds d H a a r := by
  obtain ⟨init, tests⟩ := d.all_pairs hd shape large
  exact L.transfer hd norm le_rfl (.inl rfl) (d.flat_single a r) free init tests

theorem crossing (hd : d.IsValid) (hc : d.IsFundamental) (norm : F.Normalized d H)
    {ℓ h : ℝ} (gap : d.AvoidsGap ℓ h) (low : ∀ k, (d.block k).content ≤ ℓ)
    (ab : a ≤ b) (reach : d.Reaches a h) (flat : d.Flat a b r) (free : d.Free a b r)
    (stop : ∀ k, a < k → k ≤ b → ¬d.Reaches k h) : F.AtEnds d H a b r := by
  obtain ⟨S, init, tests⟩ := d.moving_pairs hd gap low ab r flat reach stop
  exact L.transfer hd norm ab (.inr hc) flat free init tests

end BoundaryInputs
end ClassicalFPP.UnitarySignatureContext
