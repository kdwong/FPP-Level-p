import ClassicalFPP.SectionFourLemma47ProductBlockWeights
import ClassicalFPP.SectionFourTrivialCoarsenedLevi

/-! Orders on the compact blocks at an exchange or end wall. -/

set_option autoImplicit false

namespace ClassicalFPP.SectionFour

variable {n m R j b : ℕ}
local notation "I" => Fin (n + 1)
local notation "J₀" => Lemma47SplitBlock R j b
local notation "Row" => EnlargedCompactWeight.Coordinates R j b m

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin (n + 1))
local notation "fine" => lemma47ProductBlockLabel e
local notation "axes" => (lemma47ProductAxes.trans e)

/-- An order extending the order in each original compact block. -/
def lemma47WallOrder (i : I) : ℕ :=
  lemma47ProductBlockPosition e i * (n + 1) + i.val

theorem lemma47WallOrder_injective : Function.Injective (lemma47WallOrder e) := by
  intro i k h
  apply Fin.ext
  simpa [lemma47WallOrder, Nat.add_mod, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt k.isLt]
    using congrArg (fun t : ℕ ↦ t % (n + 1)) h

theorem lemma47WallOrder_lt_of_position_lt {i k : I}
    (h : lemma47ProductBlockPosition e i < lemma47ProductBlockPosition e k) :
    lemma47WallOrder e i < lemma47WallOrder e k := by
  calc
    lemma47WallOrder e i < (lemma47ProductBlockPosition e i + 1) * (n + 1) := by
      rw [lemma47WallOrder, Nat.add_mul, one_mul]
      exact Nat.add_lt_add_left i.isLt _
    _ ≤ lemma47ProductBlockPosition e k * (n + 1) := Nat.mul_le_mul_right _ h
    _ ≤ lemma47WallOrder e k := Nat.le_add_right _ _

theorem lemma47WallLabel_plane {G : Type*} (φ : Option J₀ → G) (p : Fin R) :
    (φ ∘ fine) (axes (.inl (.inl p))) = (φ ∘ fine) (axes (.inl (.inr p))) := by
  simp [lemma47ProductAxes, lemma47ProductBlockLabel]

/-- The first coordinate of any unmerged block retains its position in the
coarsening. Only a plane's upper coordinate or a trivial line can be raised. -/
theorem lemma47WallOrder_first_outside {G : Type*} (φ : Option J₀ → G) (a : G)
    (hφ : ∀ {x y}, φ x ≠ a → φ x = φ y → x = y)
    (x : Row)
    (hx : (∃ p : Fin R, x = .inl (.inl p)) ∨ (∃ p : Fin b, x = .inr (.inl (.inr p))))
    (hxa : (φ ∘ fine) (axes x) ≠ a) (i : I)
    (hi : (φ ∘ fine) i = (φ ∘ fine) (axes x)) :
    lemma47WallOrder e (axes x) ≤ lemma47WallOrder e i := by
  have hlabel : fine (axes x) = fine i := hφ hxa hi.symm
  have hzero : lemma47ProductBlockPosition e (axes x) = 0 := by
    rcases hx with ⟨p, rfl⟩ | ⟨p, rfl⟩ <;>
      simp only [Equiv.trans_apply, lemma47ProductAxes, lemma47ProductBlockPosition,
        Equiv.symm_apply_apply] <;> rfl
  by_cases hp : lemma47ProductBlockPosition e i = 0
  · rw [lemma47ProductBlockPosition_injective_in_block e _ _ hlabel (hzero.trans hp.symm)]
  · have hlt : lemma47ProductBlockPosition e (axes x) < lemma47ProductBlockPosition e i := by
      rw [hzero]
      exact Nat.pos_of_ne_zero hp
    exact (lemma47WallOrder_lt_of_position_lt e hlt).le

section Traces

variable {L : Type} [Fintype L] [DecidableEq L] (φ : Lemma47SplitBlock R j b → Option L)
local notation "I₀" => @lemma47SplitBlockAxes R j b
local notation "C" => (Equiv.trans (splitCoarseAxisEquiv (Z := Fin m) I₀ φ) e)
local notation "label" => (fun i ↦ Option.bind (fine i) φ)

omit [Fintype L] [DecidableEq L] in
/-- The regrouping of the real split diagonal carries the compact label of
each axis to the label of its actual coarsened Levi factor. -/
theorem lemma47WallLabel_coarseAxis
    (x : splitCoarseResidual (Z := Fin m) I₀ φ ⊕ Sigma (splitCoarseBlock I₀ φ)) :
    label (C x) = Sum.elim (fun _ ↦ none) (fun a ↦ some a.1) x := by
  change (lemma47ProductBlockLabel e (e (splitCoarseAxisEquiv I₀ φ x))).bind φ = _
  unfold lemma47ProductBlockLabel
  rw [Equiv.symm_apply_apply]
  rcases x with (i | ⟨⟨j, hj⟩, i⟩) | ⟨a, ⟨⟨j, hj⟩, i⟩⟩
  · rfl
  · exact hj
  · exact hj

/-- In the actual exchange Levi, the positive axes form the corresponding
fiber of the compact block labels. -/
noncomputable def lemma47WallPositiveAxisEquiv (a : L) :
    splitCoarseBlock I₀ φ a ≃ {i : I // label i = some a} := by
  let f : splitCoarseBlock I₀ φ a → {i : I // label i = some a} := fun x ↦
    ⟨C (.inr ⟨a, x⟩), lemma47WallLabel_coarseAxis e φ (.inr ⟨a, x⟩)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    have h' := (C).injective (congrArg Subtype.val h)
    exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h')).2
  · rintro ⟨i, hi⟩
    obtain ⟨x, rfl⟩ := (C).surjective i
    rw [lemma47WallLabel_coarseAxis e φ] at hi
    rcases x with z | ⟨l, x⟩
    · cases hi
    · have hla : l = a := Option.some.inj hi
      subst l
      exact ⟨x, rfl⟩

/-- The zero fiber of the compact block labels consists exactly of
the axes of the actual residual symplectic factor. -/
noncomputable def lemma47WallResidualAxisEquiv :
    splitCoarseResidual (Z := Fin m) I₀ φ ≃ {i : I // label i = none} := by
  let f : splitCoarseResidual (Z := Fin m) I₀ φ → {i : I // label i = none} := fun x ↦
    ⟨C (.inl x), lemma47WallLabel_coarseAxis e φ (.inl x)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    exact Sum.inl.inj ((C).injective (congrArg Subtype.val h))
  · rintro ⟨i, hi⟩
    obtain ⟨x, rfl⟩ := (C).surjective i
    rw [lemma47WallLabel_coarseAxis e φ] at hi
    rcases x with x | ⟨l, x⟩
    · exact ⟨x, rfl⟩
    · cases hi

/-- The trace of a compact weight on a positive wall block in the framed
coordinates equals its trace in the coordinates of the actual Levi factor. -/
theorem lemma47WallTrace_positive (β : I → ℤ) (a : L) :
    (∑ i, if label i = some a then β i else 0) =
      ∑ x : splitCoarseBlock I₀ φ a, β (C (.inr ⟨a, x⟩)) := by
  classical
  rw [← (C).sum_comp (fun i ↦ if label i = some a then β i else 0),
    Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [lemma47WallLabel_coarseAxis e φ, Sum.elim_inl, Sum.elim_inr, reduceCtorEq,
    if_false, Finset.sum_const_zero, zero_add, Option.some.injEq]
  rw [Finset.sum_eq_single a]
  · simp
  · intro l _ hla
    simp [hla]
  · simp

/-- The trace of a compact weight on the zero wall block equals the trace
in the coordinates of the actual residual symplectic factor. -/
theorem lemma47WallTrace_residual (β : I → ℤ) :
    (∑ i, if label i = none then β i else 0) =
      ∑ x : splitCoarseResidual (Z := Fin m) I₀ φ, β (C (.inl x)) := by
  classical
  rw [← (C).sum_comp (fun i ↦ if label i = none then β i else 0), Fintype.sum_sum_type]
  simp only [lemma47WallLabel_coarseAxis e φ, Sum.elim_inl, Sum.elim_inr, reduceCtorEq,
    if_true, if_false, Finset.sum_const_zero, add_zero]

/-- The trace on the actual exchange factor sums the coordinates of
the two colliding blocks. -/
theorem lemma47WallTrace_exchange (β : I → ℤ) (p q : J₀) (hpq : p ≠ q) :
    (∑ i, if (fine i).bind (splitExchangeWallLabels p q hpq) = some ⟨p, hpq⟩ then β i else 0) =
      (∑ x : I₀ p, β (e (.inr ⟨p, x⟩))) + ∑ x : I₀ q, β (e (.inr ⟨q, x⟩)) := by
  classical
  rw [lemma47WallTrace_positive e (splitExchangeWallLabels p q hpq) β ⟨p, hpq⟩]
  let F := splitExchangeWallActiveBlockEquiv I₀ p q hpq
  rw [← F.symm.sum_comp, Fintype.sum_sum_type]
  rfl

/-- The trace on the actual end factor sums the original residual
coordinates and the coordinates of the vanishing block. -/
theorem lemma47WallTrace_end (β : I → ℤ) (p : J₀) :
    (∑ i, if (fine i).bind (splitEndWallLabels p) = none then β i else 0) =
      (∑ x : Fin m, β (e (.inl x))) + ∑ x : I₀ p, β (e (.inr ⟨p, x⟩)) := by
  classical
  rw [lemma47WallTrace_residual e (splitEndWallLabels p) β]
  let F := splitEndWallResidualEquiv (Z := Fin m) I₀ p
  rw [← F.symm.sum_comp, Fintype.sum_sum_type]
  rfl

local notation "baseWeight" => (fun A k ↦ Function.comp
  (EnlargedCompactWeight.row (EnlargedCompactWeight.original A k)) (Equiv.symm axes))
local notation "tLine" a:arg => (Sum.inr (Sum.inr a) : J₀)
local notation "sLine" a:arg => (Sum.inr (Sum.inl a) : J₀)
local notation "plane" a:arg => (Sum.inl a : J₀)

private theorem base_wall_axis (A : ℤ) (k : Fin R → ℕ)
    (x : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b)) :
    baseWeight A k (e x) = (EnlargedCompactWeight.original A k).row (lemma47ProductAxes.symm x) := by
  change (EnlargedCompactWeight.original A k).row (lemma47ProductAxes.symm (e.symm (e x))) = _
  rw [Equiv.symm_apply_apply]

theorem lemma47WallTrace_original_trivialPair (A : ℤ) (k : Fin R → ℕ)
    (a c : Fin b) (h : tLine a ≠ tLine c) :
    (∑ i, if (fine i).bind (splitExchangeWallLabels (tLine a) (tLine c) h) =
        some ⟨tLine a, h⟩ then baseWeight A k i else 0) = 2 * A - 2 := by
  rw [lemma47WallTrace_exchange e]
  simp only [Fin.sum_univ_one, base_wall_axis e]
  change (A - 1) + (A - 1) = 2 * A - 2
  omega

theorem lemma47WallTrace_original_oppositePair (A : ℤ) (k : Fin R → ℕ)
    (a : Fin j) (c : Fin b) (h : sLine a ≠ tLine c) :
    (∑ i, if (fine i).bind (splitExchangeWallLabels (sLine a) (tLine c) h) =
        some ⟨sLine a, h⟩ then baseWeight A k i else 0) = 2 * A - 1 := by
  rw [lemma47WallTrace_exchange e]
  simp only [Fin.sum_univ_one, base_wall_axis e]
  change A + (A - 1) = 2 * A - 1
  omega

theorem lemma47WallTrace_original_planeLine (A : ℤ) (k : Fin R → ℕ)
    (a : Fin R) (c : Fin b) (h : plane a ≠ tLine c) :
    (∑ i, if (fine i).bind (splitExchangeWallLabels (plane a) (tLine c) h) =
        some ⟨plane a, h⟩ then baseWeight A k i else 0) = 3 * A - k a - 1 := by
  rw [lemma47WallTrace_exchange e]
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, base_wall_axis e]
  change (A + (A - (k a : ℤ))) + (A - 1) = 3 * A - k a - 1
  omega

theorem lemma47WallTrace_original_end (A : ℤ) (k : Fin R → ℕ) (a : Fin b) :
    (∑ i, if (fine i).bind (splitEndWallLabels (tLine a)) = none then baseWeight A k i else 0) =
      (m + 1 : ℕ) * A - 1 := by
  rw [lemma47WallTrace_end e]
  simp only [Fin.sum_univ_one, base_wall_axis e]
  change (∑ _ : Fin m, A) + (A - 1) = (m + 1 : ℕ) * A - 1
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring

end Traces

section Walls

variable {J : Type} [DecidableEq J]

theorem splitExchangeWallLabels_inj_off_active (p q : J) (hpq : p ≠ q)
    {x y : Option J}
    (hx : x.bind (splitExchangeWallLabels p q hpq) ≠ some ⟨p, hpq⟩)
    (h : x.bind (splitExchangeWallLabels p q hpq) = y.bind (splitExchangeWallLabels p q hpq)) :
    x = y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some v => exact ((splitExchangeWallLabels_ne_none p q hpq v) h.symm).elim
  | some u =>
    cases y with
    | none => exact ((splitExchangeWallLabels_ne_none p q hpq u) h).elim
    | some v =>
      have hu : u ≠ q := fun he ↦ hx ((splitExchangeWallLabels_eq_active p q hpq u).mpr (Or.inr he))
      have hv : v ≠ q := fun he ↦ hx (h.trans ((splitExchangeWallLabels_eq_active p q hpq v).mpr (Or.inr he)))
      simpa [splitExchangeWallLabels, hu, hv] using h

theorem splitEndWallLabels_inj_off_active (p : J)
    {x y : Option J} (hx : x.bind (splitEndWallLabels p) ≠ none)
    (h : x.bind (splitEndWallLabels p) = y.bind (splitEndWallLabels p)) :
    x = y := by
  cases x with
  | none => exact (hx rfl).elim
  | some u =>
    cases y with
    | none => exact (hx h).elim
    | some v =>
      have hu : u ≠ p := fun he ↦ hx ((splitEndWallLabels_eq_none p u).mpr he)
      have hv : v ≠ p := fun he ↦ hx (h.trans ((splitEndWallLabels_eq_none p v).mpr he))
      simpa [splitEndWallLabels, hu, hv] using h

end Walls
end ClassicalFPP.SectionFour
