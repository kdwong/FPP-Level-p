import ClassicalFPP.ExternalSymplecticParameters
import ClassicalFPP.SectionFourCentralPartition

/-! Recovery of the ordinary characters with their multiplicities. -/

noncomputable section
open scoped Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace ClassicalFPP.SectionFour
namespace RealFineSupport

variable (d : RealFineSupport)

theorem restrict_compact (F : ℝ → ℝ) (ho : ∀ t, F (-t) = -F t) :
    (d.restrict F).compact = d.compact.filter (fun x ↦ F x = 0) := by
  have h₀ := ho 0
  rw [neg_zero] at h₀
  have hz : F 0 = 0 := by linarith
  have hline : (Multiset.replicate d.lines.card (0 : ℝ)).filter (fun t ↦ F t = 0) =
      Multiset.replicate d.lines.card 0 := Multiset.filter_eq_self.mpr fun x hx ↦ by
    rw [(Multiset.mem_replicate.mp hx).2, hz]
  simp only [compact, restrict, Multiset.filter_add, Multiset.filter_map, Function.comp_def,
    hline, ho, neg_eq_zero]

theorem restrict_blocks (F : ℝ → ℝ) (ho : ∀ t, F (-t) = -F t) :
    (d.restrict F).blocks = d.blocks.filter (fun z ↦ F z.1 = 0) := by
  have h (x : ℝ) : F |x| = 0 ↔ F x = 0 := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    rw [abs_of_nonpos hx, ho, neg_eq_zero]
  simp only [blocks, restrict, Multiset.filter_add, Multiset.filter_map, Function.comp_def, h]

theorem dual_compact : d.dual.compact = d.compact.map Neg.neg := by
  simp only [compact, dual, Multiset.map_add, Multiset.map_map, Multiset.map_replicate,
    Function.comp_def, neg_neg, neg_zero]
  rw [add_comm (d.planes.map Prod.fst)]

theorem dual_blocks : d.dual.blocks = d.blocks := by
  simp only [blocks, dual, Multiset.map_map, Function.comp_def, abs_neg]

private theorem single_ne (x : ℝ) (hx : x ∈ d.single) : x ≠ 0 := by
  rintro rfl
  exact d.regular 0 hx (by simpa using hx)

theorem lineShift_eq : d.lineShift = (-1 : ℂ) ^ d.single.card := by
  have pairs (s : Multiset ℝ) :
      (s.map fun x ↦ (if 0 < x then (-1 : ℂ) else 1) * (if 0 < -x then (-1 : ℂ) else 1)).prod =
        ((s.filter (· ≠ 0)).map fun _ ↦ (-1 : ℂ)).prod := by
    induction s using Multiset.induction_on with
    | empty => rfl
    | cons x s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, ih]
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · simp [hx, hx.ne, hx.not_gt]
      · simp
      · simp [hx, hx.ne', hx.not_gt]
  have h : (d.planes.map Prod.fst).filter (· ≠ 0) = d.planes.map Prod.fst :=
    Multiset.filter_eq_self.mpr fun x hx ↦ by
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
      exact (d.positive z hz).ne'
  have hz : (Multiset.replicate d.lines.card (0 : ℝ)).filter (· ≠ 0) = 0 :=
    Multiset.filter_eq_nil.mpr fun _ hx ↦ not_not.mpr (Multiset.mem_replicate.mp hx).2
  have sq (k : ℕ) : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; simp
  rw [lineShift, pairs, compact]
  rw [Multiset.filter_add, Multiset.filter_add, Multiset.filter_add, hz,
    Multiset.filter_eq_self.mpr (d.single_ne), h, Multiset.filter_map]
  simp only [Function.comp_def, neg_ne_zero, h, Multiset.map_const', Multiset.prod_replicate,
    Multiset.card_add, Multiset.card_map, add_zero, pow_add, sq, mul_one]

private theorem compact_zero : d.compact.count 0 = d.lines.card := by
  have hs : 0 ∉ d.single := fun h ↦ d.single_ne 0 h rfl
  have hp : 0 ∉ d.planes.map Prod.fst := by
    intro h
    obtain ⟨z, hz, he⟩ := Multiset.mem_map.mp h
    exact (d.positive z hz).ne' he
  have hn : 0 ∉ (d.planes.map Prod.fst).map Neg.neg := by simpa using hp
  simp only [compact, Multiset.count_add, Multiset.count_eq_zero.mpr hs,
    Multiset.count_eq_zero.mpr hp, Multiset.count_eq_zero.mpr hn,
    Multiset.count_replicate_self, zero_add]

private theorem single_mem {x : ℝ} (h : x ∈ d.single) : x ∈ d.compact :=
  Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl h)))

private theorem plane_mem {z : ℝ × ℝ} (h : z ∈ d.planes) : z.1 ∈ d.compact :=
  Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr
    (Multiset.mem_add.mpr (.inl (Multiset.mem_map_of_mem _ h))))))

/-- All real lines lie in the factor on which the coarsening is zero.
Filtering recovers the full character of this factor. -/
theorem restrict_of_product {p q : ℕ} {u : Fin p → ℝ} {v : Fin q → ℝ}
    {d₁ d₂ : RealFineSupport} {F : ℝ → ℝ} (h : d.Product u v d₁ d₂)
    (h₀ : F 0 = 0) (h₁ : ∀ i, F (u i) ≠ 0) (h₂ : ∀ i, F (v i) = 0) :
    d.restrict F = d₂ := by
  obtain ⟨hs, hp, hl, he, hi⟩ := h
  have ext (x) (hx : x ∈ d₁.compact) : F x ≠ 0 := by
    rw [he] at hx
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
    exact h₁ i
  have inn (x) (hx : x ∈ d₂.compact) : F x = 0 := by
    rw [hi] at hx
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
    exact h₂ i
  have hz : d₁.lines = 0 := by
    by_contra hn
    exact ext 0 (Multiset.mem_add.mpr (.inr (Multiset.mem_replicate.mpr
      ⟨(Multiset.card_pos.mpr hn).ne', rfl⟩))) h₀
  have s : (d.restrict F).single = d₂.single := by
    rw [show (d.restrict F).single = d.single.filter (fun x ↦ F x = 0) from rfl,
      hs, Multiset.filter_add, Multiset.filter_eq_nil.mpr (fun x hx ↦ ext x (d₁.single_mem hx)),
      Multiset.filter_eq_self.mpr (fun x hx ↦ inn x (d₂.single_mem hx)), zero_add]
  have p : (d.restrict F).planes = d₂.planes := by
    rw [show (d.restrict F).planes = d.planes.filter (fun z ↦ F z.1 = 0) from rfl,
      hp, Multiset.filter_add, Multiset.filter_eq_nil.mpr (fun z hz ↦ ext _ (d₁.plane_mem hz)),
      Multiset.filter_eq_self.mpr (fun z hz ↦ inn _ (d₂.plane_mem hz)), zero_add]
  have l : (d.restrict F).lines = d₂.lines := hl.trans (by rw [hz, zero_add])
  generalize d.restrict F = w at s p l ⊢
  cases w
  cases d₂
  simp_all only

private def absolutePair (z : ℝ × ℝ) := (|z.1|, |z.1 + z.2|)

private theorem cartan_compact : d.cartan.map Prod.fst = d.compact := by
  simp only [cartan, compact, Multiset.map_add, Multiset.map_map, Function.comp_def,
    Multiset.map_const', add_assoc]
  change d.single.map id + _ = _
  rw [Multiset.map_id]

private theorem cartan_blocks :
    (d.cartan.map absolutePair).filter (fun z ↦ z.1 ≠ 0) = d.blocks := by
  have h : (d.planes.filter (fun z ↦ z.1 ≠ 0)) = d.planes :=
    Multiset.filter_eq_self.mpr fun z hz ↦ (d.positive z hz).ne'
  have hl : d.lines.filter (fun _ ↦ (0 : ℝ) ≠ 0) = 0 :=
    Multiset.filter_eq_nil.mpr fun _ _ hx ↦ hx rfl
  simp only [cartan, Multiset.map_add, Multiset.map_map, Multiset.filter_add, Multiset.filter_map,
    Function.comp_def, absolutePair, abs_ne_zero, hl,
    Multiset.filter_eq_self.mpr d.single_ne, h, Multiset.map_zero,
    add_zero, abs_neg, blocks]
  congr 1
  · congr 1
    apply Multiset.map_congr rfl
    intro z hz
    rw [absolutePair, abs_of_pos (d.positive z hz), add_comm]
  · apply Multiset.map_congr rfl
    intro z hz
    rw [abs_of_pos (d.positive z hz), sub_eq_add_neg, add_comm]

/-- Restore the nilradical half-sum before passing to absolute
coordinates. The signed permutation may mix axes in an equal block. -/
theorem restored {n : ℕ} {c : Fin n → ℝ} {ξ ρ : Fin n → ℂ}
    (h : d.FineCharacter c ξ ρ) (hn : ∀ z ∈ d.lines, 0 ≤ z.2) :
    d.compact = Finset.univ.val.map c ∧
    (∀ z ∈ d.lines, z.2 ∈ Finset.univ.val.map (fun i ↦ |(ξ i + ρ i).re|)) ∧
    d.blocks = (Finset.univ.filter fun i ↦ c i ≠ 0).val.map
      (fun i ↦ (|c i|, |(ξ i + ρ i).re|)) := by
  obtain ⟨ν, hc, σ, ε, hσ⟩ := h
  have he : d.cartan.map absolutePair =
      Finset.univ.val.map (fun i ↦ (|c i|, |(ξ i + ρ i).re|)) := by
    rw [hc, Multiset.map_map]
    conv_rhs => rw [← Multiset.map_univ_val_equiv σ, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro i _
    obtain ⟨h1, h2, h3⟩ := hσ i
    simp only [Function.comp_apply, absolutePair, h2, Complex.add_re, h3, sub_add_cancel,
      abs_mul, h1, one_mul]
  refine ⟨by rw [← d.cartan_compact, hc, Multiset.map_map]; rfl, ?_, ?_⟩
  · intro z hz
    have hm := Multiset.mem_map_of_mem absolutePair
      (show (0, z.2) ∈ d.cartan from Multiset.mem_add.mpr (.inr (Multiset.mem_map_of_mem _ hz)))
    rw [he] at hm
    obtain ⟨i, hi, hi'⟩ := Multiset.mem_map.mp hm
    exact Multiset.mem_map.mpr ⟨i, hi, by
      simpa [absolutePair, abs_of_nonneg (hn z hz)] using congrArg Prod.snd hi'⟩
  rw [← d.cartan_blocks, he, Multiset.filter_map]
  simp only [Function.comp_def, abs_ne_zero]
  rfl

private theorem sum_map {α β T : Type} [Fintype α] [Fintype β] (f : α ⊕ β → T) :
    Finset.univ.val.map f =
    Finset.univ.val.map (fun i ↦ f (.inl i)) + Finset.univ.val.map (fun i ↦ f (.inr i)) := by
  change (Multiset.disjSum Finset.univ.val Finset.univ.val).map f = _
  rw [Multiset.disjSum, Multiset.map_add, Multiset.map_map, Multiset.map_map]
  rfl

/-- In the central normal form all nonzero coordinates are paired.
The counts of each parity are taken from the fine character itself. -/
theorem central_profile {r s j b : ℕ} (η : Fin r → ℤ)
    (hlen : 2 * s + j + b = r)
    (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (hc : d.compact = Finset.univ.val.map (signedContent η)) :
    ∃ x y : ℕ, d.Counts x y ∧ 2 * s + x + y = r ∧
      d.compact = splitCompactProfile 0 x y (fun _ : Fin s ↦ 2) := by
  obtain ⟨hp, hn, hz⟩ := central_normal_content_counts η hlen hform
  have count (z : ℝ) : d.compact.count z =
      (Finset.univ.filter fun i ↦ signedContent η i = z).card := by
    rw [hc, Multiset.count_map, Finset.card, Finset.filter_val]
    simp only [eq_comm (a := z)]
  have hcard := (d.compact_zero.symm.trans (count 0)).trans hz
  let x := (d.lines.filter (fun z ↦ z.1 = true)).card
  let y := d.lines.card - x
  have he : x + y = j + b := by
    have hle : x ≤ d.lines.card := Multiset.card_le_card (Multiset.filter_le _ _)
    unfold y
    omega
  refine ⟨x, y, ⟨rfl, hcard.trans he.symm⟩, by omega, ?_⟩
  have h : splitCompactProfile 0 x y (fun _ : Fin s ↦ 2) =
      (Multiset.replicate s (1 / 2 : ℝ) + Multiset.replicate s (-1 / 2 : ℝ)) +
        Multiset.replicate (x + y) 0 := by
    unfold splitCompactProfile
    rw [sum_map, sum_map, sum_map]
    norm_num [Multiset.map_const', neg_div]
  rw [h, he]
  refine Multiset.ext.mpr fun z ↦ ?_
  rw [count]
  by_cases h1 : z = 1 / 2
  · rw [h1, hp]; norm_num [Multiset.count_replicate]
  by_cases h2 : z = -1 / 2
  · rw [h2, hn]; norm_num [Multiset.count_replicate]
  by_cases h0 : z = 0
  · rw [h0, hz]; norm_num [Multiset.count_replicate]
  have hnz : ∀ i, signedContent η i ≠ z := by
    intro i
    rw [central_normal_signedContent η hlen hform]
    split_ifs <;> exact Ne.symm (by assumption)
  simp only [Multiset.count_add, Multiset.count_replicate, if_neg (Ne.symm h0),
    if_neg (Ne.symm h1), if_neg (Ne.symm h2)]
  simp [hnz]

private theorem separate {S T P Q : Multiset ℝ}
    (hS : ∀ x ∈ S, -x ∉ S) (hT : ∀ x ∈ T, -x ∉ T)
    (hP : ∀ x ∈ P, 0 < x) (hQ : ∀ x ∈ Q, 0 < x)
    (h : S + (P + P.map Neg.neg) = T + (Q + Q.map Neg.neg)) : S = T ∧ P = Q := by
  have neg (A : Multiset ℝ) (x : ℝ) : (A.map Neg.neg).count x = A.count (-x) := by
    simpa only [neg_neg] using Multiset.count_map_eq_count' Neg.neg A neg_injective (-x)
  have eq (x) := congrArg (Multiset.count x) h
  simp only [Multiset.count_add, neg] at eq
  have hs : S = T := by
    refine Multiset.ext.mpr fun x ↦ ?_
    have a := eq x
    have b := eq (-x)
    rw [neg_neg] at b
    have disj (U : Multiset ℝ) (hu : ∀ x ∈ U, -x ∉ U) :
        U.count x = 0 ∨ U.count (-x) = 0 := by
      simp only [Multiset.count_eq_zero]
      exact or_iff_not_imp_left.mpr fun hx ↦ hu x (not_not.mp hx)
    have := disj S hS
    have := disj T hT
    omega
  refine ⟨hs, Multiset.ext.mpr fun x ↦ ?_⟩
  have he := eq x
  rw [hs] at he
  have zero (U : Multiset ℝ) (hu : ∀ x ∈ U, 0 < x) (y : ℝ) (hy : y ≤ 0) :
      U.count y = 0 := Multiset.count_eq_zero.mpr fun h ↦ (hu y h).not_ge hy
  rcases le_total x 0 with hx | hx
  · rw [zero P hP x hx, zero Q hQ x hx]
  rw [zero P hP _ (neg_nonpos.mpr hx), zero Q hQ _ (neg_nonpos.mpr hx)] at he
  omega

variable {m R j b : ℕ} {k : Fin R → ℕ}

theorem discrete_parameters (hk : ∀ i, 2 ≤ k i)
    (hc : d.compact = splitCompactProfile m j b k) (counts : d.Counts j b) :
    d.single = holomorphicParameter m ∧
    d.planes.map Prod.fst = Finset.univ.val.map (fun i ↦ ((k i : ℝ) - 1) / 2) := by
  apply separate d.regular
  · intro x hx hn
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨u, _, hu⟩ := Multiset.mem_map.mp hn
    linarith [Nat.cast_nonneg (α := ℝ) i.val, Nat.cast_nonneg (α := ℝ) u.val]
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
    exact d.positive z hz
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
    linarith [show (2 : ℝ) ≤ k i by exact_mod_cast hk i]
  apply add_right_cancel (b := Multiset.replicate (j + b) (0 : ℝ))
  rw [← counts.2, ← compact, hc, counts.2]
  unfold splitCompactProfile holomorphicParameter
  rw [sum_map, sum_map, sum_map]
  simp only [Multiset.map_map, Function.comp_def, Multiset.map_const', Finset.card_val,
    Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
  ac_rfl

/-- A repeated first coordinate does not determine its continuous
character. Enumerate the original pairs, preserving both entries. -/
private theorem lift_labels {α β : Type} (f : α → β) (u : Finset α) (L : Multiset (β × ℝ))
    (h : L.map Prod.fst = u.val.map f) :
    ∃ g : α → ℝ, L = u.val.map (fun i ↦ (f i, g i)) := by
  induction u using Finset.induction_on generalizing L with
  | empty =>
    have hh := congrArg Multiset.card h
    simp at hh
    exact ⟨fun _ ↦ 0, by simpa using hh⟩
  | @insert i u hi ih =>
    rw [Finset.insert_val_of_notMem hi, Multiset.map_cons] at h
    obtain ⟨⟨x,t⟩, hm, he⟩ := Multiset.mem_map.mp
      (show f i ∈ L.map Prod.fst from h.symm ▸ Multiset.mem_cons_self _ _)
    change x = f i at he
    subst x
    obtain ⟨L', rfl⟩ := Multiset.exists_cons_of_mem hm
    rw [Multiset.map_cons, Multiset.cons_inj_right] at h
    obtain ⟨g, rfl⟩ := ih L' h
    refine ⟨Function.update g i t, ?_⟩
    rw [Finset.insert_val_of_notMem hi, Multiset.map_cons, Function.update_self]
    congr 1
    exact Multiset.map_congr rfl fun a ha ↦ by
      rw [Function.update_of_ne (show a ≠ i from fun h ↦ hi (h ▸ Finset.mem_val.mp ha))]

private theorem line_labels (counts : d.Counts j b) :
    d.lines.map Prod.fst = Finset.univ.val.map (fun i : Fin j ⊕ Fin b ↦ i.isLeft) := by
  let p := fun z : Bool × ℝ ↦ z.1 = true
  have h1 : (d.lines.filter p).card = j := counts.1
  have h2 := congrArg Multiset.card (Multiset.filter_add_not p d.lines)
  rw [Multiset.card_add, h1, counts.2] at h2
  have h3 : (d.lines.filter fun z ↦ ¬p z).card = b := Nat.add_left_cancel h2
  rw [← Multiset.filter_add_not p d.lines, Multiset.map_add, sum_map]
  change _ = Finset.univ.val.map (fun _ : Fin j ↦ true) + Finset.univ.val.map (fun _ : Fin b ↦ false)
  simp only [Multiset.map_const', Finset.card_val, Finset.card_univ, Fintype.card_fin]
  congr 1
  · rw [← h1, ← Multiset.card_map Prod.fst, Multiset.eq_replicate_card]
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
    exact (Multiset.mem_filter.mp hz).2
  · rw [← h3, ← Multiset.card_map Prod.fst, Multiset.eq_replicate_card]
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
    exact Bool.eq_false_iff.mpr (Multiset.mem_filter.mp hz).2

/-- Matching the fine discrete and continuous characters determines
the shifted sign exponents on the two sets of lines. -/
theorem ordinary_parameters (hk : ∀ i, 2 ≤ k i)
    (hc : d.compact = splitCompactProfile m j b k) (counts : d.Counts j b) :
    d.single = holomorphicParameter m ∧
    ∃ t : Lemma47SplitBlock R j b → ℂ, (∀ i, conj (t i) = t i) ∧
      d.planes = Finset.univ.val.map (fun i ↦ (((k i : ℝ) - 1) / 2, (t (.inl i)).re)) ∧
      d.lines = Finset.univ.val.map (fun i : Fin j ⊕ Fin b ↦ (i.isLeft, (t (.inr i)).re)) ∧
      d.lines.map (fun l ↦ (d.lineShift * (-1 : ℂ) ^ l.1.toNat, l.2)) =
        Finset.univ.val.map (fun i : Fin j ⊕ Fin b ↦
          ((-1 : ℂ) ^ Sum.elim (fun _ ↦ m + 1) (fun _ ↦ m + 1 - 1) i, (t (.inr i)).re)) := by
  obtain ⟨hs, hp⟩ := d.discrete_parameters hk hc counts
  obtain ⟨x, hx⟩ := lift_labels _ _ _ hp
  obtain ⟨y, hy⟩ := lift_labels _ _ _ (d.line_labels counts)
  refine ⟨hs, fun i ↦ ((Sum.elim x y i : ℝ) : ℂ), fun i ↦ Complex.conj_ofReal _,
    hx, hy, ?_⟩
  have hm : d.single.card = m := by simp [hs, holomorphicParameter]
  rw [d.lineShift_eq, hy, hm, Multiset.map_map]
  apply Multiset.map_congr rfl
  rintro (i | i) _ <;> simp [pow_succ]

end RealFineSupport

open EnlargedCompactWeight

def ordinarySplitFrame {m R j b r : ℕ} (e₀ : Coordinates R j b m ≃ Fin r) :
    Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin r :=
  Fintype.equivOfCardEq (by
    have h := Fintype.card_congr e₀
    simp only [Coordinates, Fintype.card_sum, Fintype.card_fin] at h
    have h₁ (i : Fin R) : Fintype.card (lemma47SplitBlockAxes (j := j) (b := b) (.inl i)) = 2 :=
      Fintype.card_fin 2
    simp [Fintype.card_sigma, Fintype.sum_sum_type, h₁]
    omega)

end ClassicalFPP.SectionFour
