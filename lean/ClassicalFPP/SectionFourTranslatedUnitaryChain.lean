import ClassicalFPP.SectionThreeStandardUnitary

noncomputable section
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

/-- A central translation changes neither the width of a spectral gap nor
the estimate for a pair of exponents about its translated centre. -/
theorem translated_positive_block_absolute_bound {γ x δ ℓ : ℝ}
    (hγ : δ ≤ γ) (hx : 0 ≤ x) (hu : γ + x ≤ ℓ + δ) :
    |γ + x - δ| ≤ ℓ ∧ |γ - x - δ| ≤ ℓ := by
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

/-- The remaining spectrum estimate is numerical once every centre is
low and no block reaches the upper endpoint. -/
theorem unitary_translated_spectrum_bound_of_no_reaches {p q : ℕ}
    (d : UnitaryBlockDatum p q) (hd : d.IsValid) {δ ℓ h : ℝ}
    (hcontents : ∀ k, δ ≤ (d.block k).content)
    (hle : ∀ k, (d.block k).content ≤ ℓ + δ)
    (hgap : ∀ x ∈ d.spectrum, x ≤ ℓ + δ ∨ h + δ ≤ x)
    (hnoreach : ∀ k, ¬ d.Reaches k (h + δ)) :
    ∀ x ∈ d.spectrum, |x - δ| ≤ ℓ := by
  have hupper (k : Fin d.length) (i : Fin (min (d.block k).topSize (d.block k).bottomSize)) :
      (d.block k).content + (d.block k).exponent i ≤ ℓ + δ := by
    exact (hgap _ ⟨k, Or.inl ⟨i, Or.inl rfl⟩⟩).resolve_right (fun hu ↦ hnoreach k ⟨i, hu⟩)
  intro x hx
  obtain ⟨k, hk⟩ := hx
  rcases hk with ⟨i, rfl | rfl⟩ | ⟨_, rfl⟩
  · exact (translated_positive_block_absolute_bound (hcontents k) ((hd.1 k).2.2.2 i)
      (hupper k i)).1
  · exact (translated_positive_block_absolute_bound (hcontents k) ((hd.1 k).2.2.2 i)
      (hupper k i)).2
  · rw [abs_of_nonneg (sub_nonneg.mpr (hcontents k))]
    linarith [hle k]

/-- A fundamental chain attached to the translated origin cannot cross
a gap of width greater than one if none of its centres lies in the gap. -/
theorem unitary_translated_zero_chain_centres_le {p q : ℕ}
    (d : UnitaryBlockDatum p q) (hchain : d.IsFundamental) {δ ℓ h : ℝ}
    (hℓ : 0 ≤ ℓ) (hwidth : 1 < h - ℓ)
    (hfirst : ∀ k : Fin d.length, k.val = 0 → (d.block k).content ≤ δ + 1)
    (hallowed : ∀ k, (d.block k).content ≤ ℓ + δ ∨ h + δ ≤ (d.block k).content) :
    ∀ k, (d.block k).content ≤ ℓ + δ := by
  intro k
  refine WellFoundedLT.induction (motive := fun k : Fin d.length ↦ (d.block k).content ≤ ℓ + δ)
    k (fun k ih ↦ ?_)
  rcases hallowed k with hk | hk
  · exact hk
  · by_cases hzero : k.val = 0
    · have hf := hfirst k hzero
      linarith
    · let j : Fin d.length := ⟨k.val - 1, by have := k.isLt; omega⟩
      have hj : j < k := by change k.val - 1 < k.val; omega
      have hp := ih j hj
      have hs := hchain.2 j k (by change k.val - 1 + 1 = k.val; omega)
      linarith

private theorem chain_le_of_initial {m : ℕ} (c : Fin (m + 1) → ℝ) {a b : ℝ}
    (hgap : 1 < b - a) (hbase : c 0 ≤ a)
    (hallowed : ∀ i, c i ≤ a ∨ b ≤ c i)
    (hstep : ∀ i : Fin m, c i.succ - c i.castSucc ≤ 1) : ∀ i, c i ≤ a := by
  intro i
  induction i using Fin.induction with
  | zero => exact hbase
  | succ i hi =>
    rcases hallowed i.succ with hs | hs
    · exact hs
    · have := hstep i; linarith

universe u
variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] {p q : ℕ}
  (F : UnitarySignatureContext P p q)

/-- The unitary boundary theorems control a chain starting at an arbitrary
central translation. The conclusion is measured relative to that translation. -/
theorem unitary_translated_chain_absolute_spectrum_bound
    (hinterior : F.InteriorBoundaryStatement) (hexterior : F.ExteriorBoundaryStatement)
    (d : UnitaryBlockDatum p q)
    (H : (F.representation d).InvariantHermitianForm F.conjugation)
    (hd : d.IsValid) (hchain : d.IsFundamental) (hH : H.toForm.Nondegenerate)
    (hlowest : F.IsLowest d d.lowestWeight) (hpos : F.PositiveOn d H d.lowestWeight)
    {δ ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (havoid : d.AvoidsGap (ℓ + δ) (h + δ))
    (hcontents : ∀ k, δ ≤ (d.block k).content)
    {m : ℕ} (c : Fin (m + 1) → ℝ) (hzero : c 0 = δ)
    (hvalues : ∀ i, c i = δ ∨ ∃ k, c i = (d.block k).content)
    (hcover : ∀ k, ∃ i, c i = (d.block k).content)
    (hstep : ∀ i : Fin m, c i.succ - c i.castSucc ≤ 1)
    (hnoInterior : ∀ t ε i j,
      ℓ + δ < (d.block t).content → (d.block t).content < h + δ →
      d.topBlock i = t → d.bottomBlock j = t →
      d.lowestWeight.DirectionalStrict ε i j → ¬ F.DirectionalWitness d H ε i j)
    (hnoExterior : ∀ a b ε i j, d.Reaches a (h + δ) → a ≤ b →
      d.IsSemisphericalOn a b ε → d.IsChainDirection a b ε i j →
      d.lowestWeight.DirectionalStrict ε i j → ¬ F.DirectionalWitness d H ε i j) :
    ∀ x ∈ d.spectrum, |x - δ| ≤ ℓ := by
  have hcenter (k : Fin d.length) :
      (d.block k).content ≤ ℓ + δ ∨ h + δ ≤ (d.block k).content := by
    by_contra hn
    have hl : ℓ + δ < (d.block k).content := lt_of_not_ge (fun hp ↦ hn (Or.inl hp))
    have hh : (d.block k).content < h + δ := lt_of_not_ge (fun hp ↦ hn (Or.inr hp))
    obtain ⟨t, ε, i, j, _, htl, hth, hti, htj, hstrict, hw⟩ :=
      hinterior d k H (ℓ + δ) (h + δ) hd hchain hH hlowest hpos havoid hl hh
    exact hnoInterior t ε i j htl hth hti htj hstrict hw
  have hallowed (i : Fin (m + 1)) : c i ≤ ℓ + δ ∨ h + δ ≤ c i := by
    rcases hvalues i with hi | ⟨k, hi⟩
    · exact Or.inl (by rw [hi]; linarith)
    · exact hi ▸ hcenter k
  have hall := chain_le_of_initial c havoid.1 (by rw [hzero]; linarith) hallowed hstep
  have hle (k : Fin d.length) : (d.block k).content ≤ ℓ + δ := by
    obtain ⟨i, hi⟩ := hcover k
    exact hi ▸ hall i
  have hnoreach (a : Fin d.length) : ¬ d.Reaches a (h + δ) := by
    intro ha
    obtain ⟨a', b, ε, i, j, ha', hab, hsemi, hdir, hstrict, hw⟩ :=
      hexterior d H (ℓ + δ) (h + δ) hd hchain hH hlowest hpos havoid hle ⟨a, ha⟩
    exact hnoExterior a' b ε i j ha' hab hsemi hdir hstrict hw
  exact unitary_translated_spectrum_bound_of_no_reaches d hd hcontents hle havoid.2 hnoreach

end ClassicalFPP.SectionFour
