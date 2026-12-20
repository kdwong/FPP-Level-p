import ClassicalFPP.SectionFourCentralOrdinaryPlaneCoordinates
import ClassicalFPP.SectionFourCentralContents

/-! The four distinct cross roots per paired plane at a residual axis. -/

noncomputable section
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 700000

namespace ClassicalFPP.SectionFour

private theorem signed_single_sum_injective
    {I J : Type*} [DecidableEq J] (f : I ↪ J) (a : J)
    (hfa : ∀ i, f i ≠ a) (c : I → ℤ) (hc : ∀ i, c i ≠ 0) :
    Function.Injective (fun p : I × Bool ↦
      (Pi.single (f p.1) (c p.1) : J → ℤ) +
        Pi.single a (if p.2 then 1 else -1)) := by
  rintro ⟨i, u⟩ ⟨j, v⟩ h
  have hij : f i = f j := by
    by_contra hne
    have he := congrFun h (f i)
    simp only [Pi.add_apply, Pi.single_apply, if_pos rfl,
      if_neg (hfa i), if_neg hne, add_zero, zero_add] at he
    exact hc i he
  have hi : i = j := f.injective hij
  subst j
  have he := congrFun h a
  have hai : a ≠ f i := Ne.symm (hfa i)
  simp only [Pi.add_apply, Pi.single_apply, if_neg hai, if_pos rfl, zero_add] at he
  have huv : u = v := by cases u <;> cases v <;> simp_all
  subst v
  rfl

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

private def pairedAxis : (Fin s × Fin 2) ↪ Fin n where
  toFun p := (centralOrdinaryPlaneIndex s hs ⟨p.1.val, by omega⟩ p.1.isLt p.2).val
  inj' := by
    rintro ⟨i, u⟩ ⟨j, v⟩ h
    have hi : i = j := by
      apply Fin.ext
      have he := congrArg (centralSplitAxis s hs) h
      have hu := (centralOrdinaryPlaneIndex s hs ⟨i.val, by omega⟩ i.isLt u).property
      have hv := (centralOrdinaryPlaneIndex s hs ⟨j.val, by omega⟩ j.isLt v).property
      rw [hu, hv] at he
      have hval : i.val = j.val := congrArg (fun k : Fin (n - s) ↦ k.val) he
      exact hval
    subst j
    have huv : u = v := (centralOrdinaryPlaneIndex s hs ⟨i.val, by omega⟩ i.isLt).injective
      (Subtype.ext h)
    subst v
    rfl

private theorem pairedAxis_zero (i : Fin s) :
    pairedAxis s hs (i, 0) = centralSplitAxisRepresentative s ⟨i.val, by omega⟩ :=
  centralOrdinaryPlaneIndex_zero s hs ⟨i.val, lt_of_lt_of_le i.isLt (by omega)⟩ i.isLt

private theorem pairedAxis_one (i : Fin s) :
    pairedAxis s hs (i, 1) = (centralSplitAxisRepresentative s ⟨i.val, by omega⟩).rev :=
  centralOrdinaryPlaneIndex_one s hs ⟨i.val, lt_of_lt_of_le i.isLt (by omega)⟩ i.isLt

private theorem pairedAxis_ne_residual (ell : Fin n) (hell : s ≤ ell.val ∧ ell.val < n - s)
    (i : Fin s × Fin 2) : pairedAxis s hs i ≠ ell := by
  rcases i with ⟨i, u⟩
  have hsn : s ≤ n - s := by omega
  let q : Fin (n - s) := ⟨i.val, lt_of_lt_of_le i.isLt hsn⟩
  have hq : q.val < s := i.isLt
  intro he
  change (centralOrdinaryPlaneIndex s hs q hq u).val = ell at he
  have hm := (centralOrdinaryPlaneIndex s hs q hq u).property
  have ht : centralSplitAxis s hs ell = q :=
    (congrArg (centralSplitAxis s hs) he).symm.trans hm
  rcases (centralSplitAxis_eq_iff s hs q ell).mp ht with h | ⟨_, h⟩
  · have hv : ell.val = i.val := congrArg (fun k : Fin n ↦ k.val) h
    have hi := i.isLt
    omega
  · have hv := congrArg (fun k : Fin n ↦ k.val) h
    simp only [Fin.val_rev, centralSplitAxisRepresentative, q, Fin.val_mk] at hv
    have hi := i.isLt
    omega

/-- The positive cross roots meeting a prescribed residual axis, in
integer coordinates of the original common Cartan. -/
def centralResidualCrossRoot (ell : Fin n) (p : (Fin s × Fin 2) × Bool) : Fin n → ℤ :=
  Pi.single (pairedAxis s hs p.1) (if p.1.2 = 0 then 1 else -1) +
    Pi.single ell (if p.2 then 1 else -1)

theorem centralResidualCrossRoot_injective
    (ell : Fin n) (hell : s ≤ ell.val ∧ ell.val < n - s) :
    Function.Injective (centralResidualCrossRoot s hs ell) :=
  signed_single_sum_injective (pairedAxis s hs) ell (pairedAxis_ne_residual s hs ell hell)
    (fun i ↦ if i.2 = 0 then 1 else -1) (fun i ↦ by split_ifs <;> norm_num)

theorem centralResidualCrossRoot_axis
    (ell : Fin n) (hell : s ≤ ell.val ∧ ell.val < n - s)
    (p : (Fin s × Fin 2) × Bool) :
    centralResidualCrossRoot s hs ell p ell = if p.2 then 1 else -1 := by
  simp only [centralResidualCrossRoot, Pi.add_apply, Pi.single_apply,
    if_neg (Ne.symm (pairedAxis_ne_residual s hs ell hell p.1)), if_pos rfl, ite_true, zero_add]

/-- Every cross-root vector has positive grading value one half. -/
theorem centralResidualCrossRoot_grading {j b : ℕ}
    (mu : Fin n → ℤ) (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (ell : Fin n) (hell : s ≤ ell.val ∧ ell.val < n - s)
    (p : (Fin s × Fin 2) × Bool) :
    (∑ k, (centralResidualCrossRoot s hs ell p k : ℝ) * signedContent mu k) = 1 / 2 := by
  have hsum (a : Fin n) (z : ℤ) :
      (∑ k, ((Pi.single a z : Fin n → ℤ) k : ℝ) * signedContent mu k) =
        (z : ℝ) * signedContent mu a := by
    simp [Pi.single_apply, ite_mul]
  have hzero : signedContent mu ell = 0 := by
    rw [central_normal_signedContent mu hlen hform, if_neg (by omega), if_pos hell.2]
  simp only [centralResidualCrossRoot, Pi.add_apply, Int.cast_add, add_mul,
    Finset.sum_add_distrib, hsum, hzero, mul_zero, add_zero]
  rcases p with ⟨⟨i, u⟩, v⟩
  have hi := i.isLt
  fin_cases u
  · change ((if (0 : Fin 2) = 0 then 1 else -1 : ℤ) : ℝ) *
      signedContent mu (pairedAxis s hs (i, 0)) = _
    rw [if_pos rfl, Int.cast_one, pairedAxis_zero,
      central_normal_signedContent mu hlen hform]
    simp only [centralSplitAxisRepresentative, Fin.val_mk, one_mul]
    exact if_pos hi
  · change ((if (1 : Fin 2) = 0 then 1 else -1 : ℤ) : ℝ) *
      signedContent mu (pairedAxis s hs (i, 1)) = _
    rw [if_neg (by decide), Int.cast_neg, Int.cast_one, pairedAxis_one,
      central_normal_signedContent mu hlen hform, if_neg (by simp only [centralSplitAxisRepresentative, Fin.val_rev]; omega),
      if_neg (by simp only [centralSplitAxisRepresentative, Fin.val_rev]; omega)]
    norm_num

/-- A type-C root in integer coordinates: the difference of the two
signed coordinate vectors indexed by p and q. -/
def integerSymplecticRoot {m : ℕ} (p q : Fin m ⊕ Fin m) : Fin m → ℤ :=
  Pi.single (Sum.elim id id p) (Sum.elim (fun _ ↦ (1 : ℤ)) (fun _ ↦ -1) p) +
    Pi.single (Sum.elim id id q) (-Sum.elim (fun _ ↦ (1 : ℤ)) (fun _ ↦ -1) q)

private theorem integerWeightedSum_single {m : ℕ} (c : Fin m → ℝ)
    (a : Fin m) (z : ℤ) :
    (∑ k, ((Pi.single a z : Fin m → ℤ) k : ℝ) * c k) = (z : ℝ) * c a := by
  simp [Pi.single_apply, ite_mul]

private theorem positive_single_cross_root {j b : ℕ}
    (mu : Fin n → ℤ) (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (ell i : Fin n) (z w : ℤ) (hz : z = 1 ∨ z = -1) (hw : w = 1 ∨ w = -1)
    (hgrade : 0 < (z : ℝ) * signedContent mu i) :
    ∃ p, centralResidualCrossRoot s hs ell p =
      (Pi.single i z : Fin n → ℤ) + Pi.single ell w := by
  let v : Bool := decide (w = 1)
  have hv : (if v then 1 else -1 : ℤ) = w := by
    rcases hw with h | h <;> simp [v, h]
  rcases hz with rfl | rfl
  · have hi : i.val < s := by
      by_contra h
      rw [central_normal_signedContent mu hlen hform, if_neg h] at hgrade
      split_ifs at hgrade <;> norm_num at hgrade
    let k : Fin s := ⟨i.val, hi⟩
    have ha : pairedAxis s hs (k, 0) = i :=
      (pairedAxis_zero s hs k).trans (Fin.ext rfl)
    refine ⟨((k, 0), v), ?_⟩
    change (Pi.single (pairedAxis s hs (k, 0)) (if (0 : Fin 2) = 0 then (1 : ℤ) else -1) : Fin n → ℤ) +
      Pi.single ell (if v then 1 else -1) = _
    rw [ha, if_pos rfl, hv]
  · have hi : n - s ≤ i.val := by
      by_contra h
      rw [central_normal_signedContent mu hlen hform] at hgrade
      split_ifs at hgrade <;> norm_num at hgrade <;> omega
    let k : Fin s := ⟨i.rev.val, by have hin := i.isLt; simp only [Fin.val_rev]; omega⟩
    have ha : pairedAxis s hs (k, 1) = i := by
      rw [pairedAxis_one]
      have hk : centralSplitAxisRepresentative s ⟨k.val, by omega⟩ = i.rev := Fin.ext rfl
      rw [hk, Fin.rev_rev]
    refine ⟨((k, 1), v), ?_⟩
    change (Pi.single (pairedAxis s hs (k, 1)) (if (1 : Fin 2) = 0 then (1 : ℤ) else -1) : Fin n → ℤ) +
      Pi.single ell (if v then 1 else -1) = _
    rw [ha, if_neg (by decide), hv]

private theorem two_single_cross_root {j b : ℕ}
    (mu : Fin n → ℤ) (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (ell : Fin n) (hell : s ≤ ell.val ∧ ell.val < n - s)
    (i k : Fin n) (z w : ℤ) (hz : z = 1 ∨ z = -1) (hw : w = 1 ∨ w = -1)
    (haxis : |((Pi.single i z + Pi.single k w : Fin n → ℤ) ell)| = 1)
    (hgrade : 0 < ∑ a, ((Pi.single i z + Pi.single k w : Fin n → ℤ) a : ℝ) *
      signedContent mu a) :
    ∃ p, centralResidualCrossRoot s hs ell p =
      (Pi.single i z : Fin n → ℤ) + Pi.single k w := by
  have hzero : signedContent mu ell = 0 := by
    rw [central_normal_signedContent mu hlen hform, if_neg (by omega), if_pos hell.2]
  have hik : i = ell ∨ k = ell := by
    by_contra h
    push_neg at h
    simp [Pi.single_apply, Ne.symm h.1, Ne.symm h.2, h.1, h.2] at haxis
  simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib,
    integerWeightedSum_single] at hgrade
  rcases hik with hi | hk
  · subst i
    rw [hzero, mul_zero, zero_add] at hgrade
    obtain ⟨p, hp⟩ := positive_single_cross_root s hs mu hlen hform ell k w z hw hz hgrade
    exact ⟨p, hp.trans (add_comm _ _)⟩
  · subst k
    rw [hzero, mul_zero, add_zero] at hgrade
    exact positive_single_cross_root s hs mu hlen hform ell i z w hz hw hgrade

/-- The explicitly counted family exhausts the positive type-C root
words on which the residual coordinate sign acts negatively. -/
theorem centralResidualCrossRoot_exhausts {j b : ℕ}
    (mu : Fin n → ℤ) (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (ell : Fin n) (hell : s ≤ ell.val ∧ ell.val < n - s)
    (p q : Fin n ⊕ Fin n)
    (haxis : |integerSymplecticRoot p q ell| = 1)
    (hgrade : 0 < ∑ a, (integerSymplecticRoot p q a : ℝ) * signedContent mu a) :
    ∃ t, centralResidualCrossRoot s hs ell t = integerSymplecticRoot p q := by
  apply two_single_cross_root s hs mu hlen hform ell hell
    (Sum.elim id id p) (Sum.elim id id q) _ _ _ _ haxis hgrade
  · cases p <;> simp
  · cases q <;> simp

theorem centralResidualCrossRoot_card
    (ell : Fin n) (hell : s ≤ ell.val ∧ ell.val < n - s) :
    (Finset.univ.image (centralResidualCrossRoot s hs ell)).card = 4 * s := by
  rw [Finset.card_image_of_injective _ (centralResidualCrossRoot_injective s hs ell hell)]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

/-- The finite type-C root set in integer coordinates, without
repeated signed matrix positions. -/
def integerSymplecticRootSet (m : ℕ) : Finset (Fin m → ℤ) :=
  Finset.univ.offDiag.image (fun p : (Fin m ⊕ Fin m) × (Fin m ⊕ Fin m) ↦
    integerSymplecticRoot p.1 p.2)

private theorem cross_root_is_word
    (ell : Fin n) (hell : s ≤ ell.val ∧ ell.val < n - s)
    (t : (Fin s × Fin 2) × Bool) :
    centralResidualCrossRoot s hs ell t ∈ integerSymplecticRootSet n := by
  let a := pairedAxis s hs t.1
  let p : Fin n ⊕ Fin n := if t.1.2 = 0 then Sum.inl a else Sum.inr a
  let q : Fin n ⊕ Fin n := if t.2 then Sum.inr ell else Sum.inl ell
  have ha : a ≠ ell := pairedAxis_ne_residual s hs ell hell t.1
  have hpq : p ≠ q := by
    by_cases hu : t.1.2 = 0 <;> cases hv : t.2 <;> simp [p, q, hu, hv, ha]
  apply Finset.mem_image.mpr
  refine ⟨(p, q), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hpq⟩, ?_⟩
  by_cases hu : t.1.2 = 0 <;> cases hv : t.2 <;>
    simp [integerSymplecticRoot, centralResidualCrossRoot, p, q, a, hu, hv]

/-- Exact exhaustion, including every long and short type-C root. -/
theorem centralResidualRootSet_eq_crossRoots {j b : ℕ}
    (mu : Fin n → ℤ) (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (ell : Fin n) (hell : s ≤ ell.val ∧ ell.val < n - s) :
    (integerSymplecticRootSet n).filter (fun x ↦ |x ell| = 1 ∧
      0 < ∑ a, (x a : ℝ) * signedContent mu a) =
        Finset.univ.image (centralResidualCrossRoot s hs ell) := by
  ext x
  constructor
  · intro hx
    obtain ⟨hmem, haxis, hgrade⟩ := Finset.mem_filter.mp hx
    obtain ⟨⟨p, q⟩, _, rfl⟩ := Finset.mem_image.mp hmem
    obtain ⟨t, ht⟩ := centralResidualCrossRoot_exhausts s hs mu hlen hform ell hell p q
      haxis hgrade
    exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ht⟩
  · intro hx
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_filter.mpr ⟨cross_root_is_word s hs ell hell t, ?_, ?_⟩
    · rw [centralResidualCrossRoot_axis s hs ell hell t]
      cases t.2 <;> norm_num
    · rw [centralResidualCrossRoot_grading s hs mu hlen hform ell hell t]
      norm_num

/-- There are exactly four positive roots per paired plane on which a
fixed residual coordinate sign is negative. -/
theorem centralResidualRootSet_negative_sign_card {j b : ℕ}
    (mu : Fin n → ℤ) (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (ell : Fin n) (hell : s ≤ ell.val ∧ ell.val < n - s) :
    ((integerSymplecticRootSet n).filter (fun x ↦ |x ell| = 1 ∧
      0 < ∑ a, (x a : ℝ) * signedContent mu a)).card = 4 * s := by
  have hs : 2 * s ≤ n := by omega
  rw [centralResidualRootSet_eq_crossRoots s hs mu hlen hform ell hell]
  exact centralResidualCrossRoot_card s hs ell hell

end ClassicalFPP.SectionFour
