import ClassicalFPP.SectionFourLemma47RationalCompactProduct
import ClassicalFPP.SectionFourLemma47CompactProduct

/-! Split Levi subgroups at the walls obtained by grouping enlarged blocks. -/

noncomputable section

open Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

section Coarsening

variable {Z J L : Type} (I : J → Type) (φ : J → Option L)

/-- Coordinates assigned to grade zero join the original residual block. -/
abbrev splitCoarseResidual := Z ⊕ (Σ j : {j // φ j = none}, I j.val)

/-- The coordinates of a nonzero coarser block are all the coordinates
of the original blocks assigned to it. -/
abbrev splitCoarseBlock (a : L) := Σ j : {j // φ j = some a}, I j.val

private def splitCoarseAxisForward :
    splitCoarseResidual (Z := Z) I φ ⊕ Sigma (splitCoarseBlock I φ) → Z ⊕ Sigma I
  | .inl (.inl z) => .inl z
  | .inl (.inr ⟨j, i⟩) => .inr ⟨j.val, i⟩
  | .inr ⟨_, ⟨j, i⟩⟩ => .inr ⟨j.val, i⟩

private def splitCoarseAxisBackward :
    Z ⊕ Sigma I → splitCoarseResidual (Z := Z) I φ ⊕ Sigma (splitCoarseBlock I φ)
  | .inl z => .inl (.inl z)
  | .inr ⟨j, i⟩ => match h : φ j with
    | none => .inl (.inr ⟨⟨j, h⟩, i⟩)
    | some a => .inr ⟨a, ⟨⟨j, h⟩, i⟩⟩

/-- Regrouping the coordinates at a real split wall. -/
def splitCoarseAxisEquiv : (splitCoarseResidual (Z := Z) I φ ⊕ Sigma (splitCoarseBlock I φ)) ≃
    Z ⊕ Sigma I where
  toFun := splitCoarseAxisForward I φ
  invFun := splitCoarseAxisBackward I φ
  left_inv := by
    rintro ((z | ⟨⟨j, hj⟩, i⟩) | ⟨a, ⟨⟨j, hj⟩, i⟩⟩)
    · rfl
    · dsimp only [splitCoarseAxisForward, splitCoarseAxisBackward]
      split
      · rfl
      · rename_i b hb
        rw [hj] at hb
        cases hb
    · dsimp only [splitCoarseAxisForward, splitCoarseAxisBackward]
      split
      · rename_i hb
        rw [hj] at hb
        cases hb
      · rename_i b hb
        have hab := Option.some.inj (hb.symm.trans hj)
        subst b
        rfl
  right_inv := by
    rintro (z | ⟨j, i⟩)
    · rfl
    · change splitCoarseAxisForward I φ (match h : φ j with
          | none => .inl (.inr ⟨⟨j, h⟩, i⟩)
          | some a => .inr ⟨a, ⟨⟨j, h⟩, i⟩⟩) = .inr ⟨j, i⟩
      split <;> rfl
/-- On the original coordinates, the coarsened split diagonal replaces
each original positive-block value by its assigned coarser value or zero. -/
theorem splitCoarseAxis_eq {n : ℕ} [Fintype Z] [DecidableEq Z]
    [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
    [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    (e : Z ⊕ Sigma I ≃ Fin n) (d : L → ℝ) :
    lemma47SplitAxis (splitCoarseBlock I φ) ((splitCoarseAxisEquiv I φ).trans e) d =
      lemma47SplitAxis I e (fun j ↦ (φ j).elim 0 d) := by
  let c := splitCoarseAxisEquiv (Z := Z) I φ
  funext x
  obtain ⟨u, rfl⟩ := (c.trans e).surjective x
  have hl := (c.trans e).symm_apply_apply u
  have hr := e.symm_apply_apply (c u)
  change Sum.elim (fun _ : splitCoarseResidual I φ ↦ (0 : ℝ))
    (fun i : Sigma (splitCoarseBlock I φ) ↦ d i.1) ((c.trans e).symm ((c.trans e) u)) =
      Sum.elim (fun _ : Z ↦ (0 : ℝ)) (fun i : Sigma I ↦ (φ i.1).elim 0 d) (e.symm (e (c u)))
  rw [hl, hr]
  rcases u with (z | ⟨⟨j, hj⟩, i⟩) | ⟨a, ⟨⟨j, hj⟩, i⟩⟩
  · rfl
  · change (0 : ℝ) = (φ j).elim 0 d
    rw [hj]; rfl
  · change d a = (φ j).elim 0 d
    rw [hj]; rfl
end Coarsening

section Levi

variable {Z J A : Type} [Fintype Z] [DecidableEq Z] [Fintype J] [DecidableEq J]
  [Fintype A] [DecidableEq A] (I : J → Type) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]

local notation "swt" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

/-- The real split Levi is the centralizer of the signed diagonal. -/
theorem mem_symplecticSplitFlagLevi_iff_commute (x : A → ℝ) (g : Matrix.symplecticGroup A ℝ) :
    g ∈ symplecticSplitFlagParabolic x ⊓ symplecticSplitFlagParabolic (-x) ↔
      Commute g.val (Matrix.diagonal (swt x)) := by
  have hn (i : A ⊕ A) : swt (-x) i = -(swt x i) := by cases i <;> rfl
  change g.val.BlockTriangular (fun i ↦ -swt x i) ∧
    g.val.BlockTriangular (fun i ↦ -swt (-x) i) ↔ _
  rw [show (fun i ↦ -swt (-x) i) = swt x from funext (fun i ↦ by rw [hn, neg_neg])]
  have hc := commute_realDiagonal_iff_support (R := ℝ) (swt x) g.val
  rw [show Matrix.diagonal (fun i ↦ algebraMap ℝ ℝ (swt x i)) = Matrix.diagonal (swt x) from rfl] at hc
  rw [hc]
  constructor
  · rintro ⟨h, h'⟩ i j hij
    rcases lt_or_gt_of_ne hij with hij | hij
    · exact h (neg_lt_neg hij)
    · exact h' hij
  · intro h
    exact ⟨fun {i j} hij ↦ h i j (ne_of_lt (neg_lt_neg_iff.mp hij)),
      fun {i j} hij ↦ h i j (ne_of_gt hij)⟩

variable {n : ℕ} (e : Z ⊕ Sigma I ≃ Fin n) (d : J → ℝ)

/-- The centralizer in product coordinates is the actual intersection
of the two opposed real flag parabolics in the original coordinates. -/
def realSplitFlagLevi_reindex :
    lemma47SplitLevi (Z := Z) (S := ℝ) I d ≃*
      ↥(symplecticSplitFlagParabolic (lemma47SplitAxis I e d) ⊓
        symplecticSplitFlagParabolic (-lemma47SplitAxis I e d)) := by
  let f := symplecticReindex (S := ℝ) e
  let x := lemma47SplitAxis I e d
  let W := Matrix.diagonal (lemma47LeviSplitWeights (Z := Z) I d)
  have hW : symplecticCoordinateReindex e W = Matrix.diagonal (swt x) := by
    ext i j
    obtain ⟨a, rfl⟩ := (Equiv.sumCongr e e).surjective i
    obtain ⟨b, rfl⟩ := (Equiv.sumCongr e e).surjective j
    simp only [symplecticCoordinateReindex, Matrix.coe_reindexAlgEquiv,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    by_cases h : a = b
    · subst b
      simp only [W, Matrix.diagonal_apply_eq]
      cases a with
      | inl a =>
        change Sum.elim (fun _ : Z ↦ 0) (fun i : Sigma I ↦ d i.1) a = x (e a)
        exact (congrArg _ (e.symm_apply_apply a)).symm
      | inr a =>
        change -Sum.elim (fun _ : Z ↦ 0) (fun i : Sigma I ↦ d i.1) a = -x (e a)
        exact congrArg Neg.neg (congrArg _ (e.symm_apply_apply a)).symm
    · rw [show W a b = 0 from Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (fun he ↦ h
        ((Equiv.sumCongr e e).injective he))]
  have hm (g : Matrix.symplecticGroup (Z ⊕ Sigma I) ℝ) :
      f g ∈ symplecticSplitFlagParabolic x ⊓ symplecticSplitFlagParabolic (-x) ↔
        g ∈ lemma47SplitLevi (Z := Z) (S := ℝ) I d := by
    rw [mem_symplecticSplitFlagLevi_iff_commute, ← hW]
    change Commute (symplecticCoordinateReindex e g.val) (symplecticCoordinateReindex e W) ↔
      Commute g.val W
    rw [Commute, Commute, SemiconjBy, SemiconjBy, ← map_mul, ← map_mul, (symplecticCoordinateReindex e).injective.eq_iff]
  exact
    { toFun := fun g ↦ ⟨f g.val, (hm g.val).mpr g.property⟩
      invFun := fun g ↦ ⟨f.symm g.val, (hm (f.symm g.val)).mp (by rw [MulEquiv.apply_symm_apply]; exact g.property)⟩
      left_inv := fun g ↦ Subtype.ext (f.symm_apply_apply g.val)
      right_inv := fun g ↦ Subtype.ext (f.apply_symm_apply g.val)
      map_mul' := fun g h ↦ Subtype.ext (map_mul f g.val h.val) }

/-- Reindexing preserves the orthogonality equation on the split Levi. -/
theorem realSplitFlagLevi_reindex_orthogonal (g : lemma47SplitLevi (Z := Z) (S := ℝ) I d) :
    (realSplitFlagLevi_reindex I e d g).val.val ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ ↔
      g.val.val ∈ Matrix.orthogonalGroup ((Z ⊕ Sigma I) ⊕ (Z ⊕ Sigma I)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff', Matrix.mem_orthogonalGroup_iff']
  let F := symplecticCoordinateReindex (S := ℝ) e
  change (F g.val.val).transpose * F g.val.val = 1 ↔ g.val.val.transpose * g.val.val = 1
  have h : (F g.val.val).transpose = F g.val.val.transpose := rfl
  rw [h, ← map_mul, ← map_one F, F.injective.eq_iff]
end Levi
section Product

variable {Z J L : Type} {n : ℕ} [Fintype Z] [DecidableEq Z] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] (I : J → Type) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  (φ : J → Option L) (e : Z ⊕ Sigma I ≃ Fin n)

/-- The split Levi of a coarsened flag consists of the symplectic group
on the combined zero block and the general linear groups on the combined
positive blocks. The equivalence takes values in the original symplectic group. -/
def realSplitCoarseLeviEquiv (d : L → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d) :
    (Matrix.symplecticGroup (splitCoarseResidual (Z := Z) I φ) ℝ ×
      (∀ a, Matrix.GeneralLinearGroup (splitCoarseBlock I φ a) ℝ)) ≃*
      ↥(symplecticSplitFlagParabolic (lemma47SplitAxis I e (fun j ↦ (φ j).elim 0 d)) ⊓
        symplecticSplitFlagParabolic (-lemma47SplitAxis I e (fun j ↦ (φ j).elim 0 d))) :=
  ((lemma47SplitLeviEquiv (splitCoarseBlock I φ) d hd he).trans
    (realSplitFlagLevi_reindex (splitCoarseBlock I φ) ((splitCoarseAxisEquiv I φ).trans e) d)).trans
    (MulEquiv.subgroupCongr (congrArg (fun x ↦
      symplecticSplitFlagParabolic x ⊓ symplecticSplitFlagParabolic (-x))
      (splitCoarseAxis_eq I φ e d)))

/-- On the compact intersection, the same product coordinates give the
orthogonal symplectic group on the zero block and each full orthogonal
group on the positive blocks. -/
theorem realSplitCoarseLeviEquiv_orthogonal_iff (d : L → ℝ) (hd : ∀ i, 0 < d i)
    (he : Function.Injective d) (A : Matrix.symplecticGroup (splitCoarseResidual (Z := Z) I φ) ℝ)
    (B : ∀ a, Matrix.GeneralLinearGroup (splitCoarseBlock I φ a) ℝ) :
    (realSplitCoarseLeviEquiv I φ e d hd he (A, B)).val.val ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ ↔
      A.val ∈ Matrix.orthogonalGroup _ ℝ ∧
        ∀ a, (B a).val ∈ Matrix.orthogonalGroup _ ℝ := by
  let u := lemma47SplitLeviEquiv (splitCoarseBlock I φ) d hd he (A, B)
  change (realSplitFlagLevi_reindex (splitCoarseBlock I φ) ((splitCoarseAxisEquiv I φ).trans e) d u).val.val
      ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ ↔ _
  exact (realSplitFlagLevi_reindex_orthogonal (splitCoarseBlock I φ)
    ((splitCoarseAxisEquiv I φ).trans e) d u).trans
      (lemma47SplitLeviEquiv_orthogonal_iff (splitCoarseBlock I φ) d hd he A B)
end Product
section Walls

variable {J : Type} [DecidableEq J]

/-- At a wall joining two nonzero blocks, the second label is identified
with the first label. -/
def splitExchangeWallLabels (p q : J) (hpq : p ≠ q) (i : J) : Option {j : J // j ≠ q} :=
  some (if h : i = q then ⟨p, hpq⟩ else ⟨i, h⟩)

/-- At the end wall the moving label joins the zero block. -/
def splitEndWallLabels (p : J) (i : J) : Option {j : J // j ≠ p} :=
  if h : i = p then none else some ⟨i, h⟩

@[simp]
theorem splitExchangeWallLabels_ne_none (p q : J) (hpq : p ≠ q) (i : J) :
    splitExchangeWallLabels p q hpq i ≠ none := by
  simp [splitExchangeWallLabels]

/-- The merged positive block is the union of the two prescribed blocks. -/
theorem splitExchangeWallLabels_eq_active (p q : J) (hpq : p ≠ q) (i : J) :
    splitExchangeWallLabels p q hpq i = some ⟨p, hpq⟩ ↔ i = p ∨ i = q := by
  by_cases h : i = q
  · simp [splitExchangeWallLabels, h]
  · simp [splitExchangeWallLabels, h]

/-- Exactly the line of the end wall joins the original residual axes. -/
theorem splitEndWallLabels_eq_none (p i : J) : splitEndWallLabels p i = none ↔ i = p := by
  by_cases h : i = p <;> simp [splitEndWallLabels, h]

/-- The active general linear factor of an exchange acts on the direct
sum of the axes of the exchanged blocks. -/
def splitExchangeWallActiveBlockEquiv (I : J → Type) (p q : J) (hpq : p ≠ q) :
    splitCoarseBlock I (splitExchangeWallLabels p q hpq) ⟨p, hpq⟩ ≃ I p ⊕ I q := by
  let a : {i // splitExchangeWallLabels p q hpq i = some ⟨p, hpq⟩} :=
    ⟨p, (splitExchangeWallLabels_eq_active p q hpq p).mpr (Or.inl rfl)⟩
  let b : {i // splitExchangeWallLabels p q hpq i = some ⟨p, hpq⟩} :=
    ⟨q, (splitExchangeWallLabels_eq_active p q hpq q).mpr (Or.inr rfl)⟩
  let lift : I p ⊕ I q → splitCoarseBlock I (splitExchangeWallLabels p q hpq) ⟨p, hpq⟩ :=
    Sum.elim (fun u ↦ ⟨a, u⟩) (fun u ↦ ⟨b, u⟩)
  refine (Equiv.ofBijective lift ⟨?_, ?_⟩).symm
  · intro x y h
    rcases x with x | x <;> rcases y with y | y
    · exact congrArg Sum.inl (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    · exact (hpq (congrArg (fun u ↦ u.1.val) h)).elim
    · exact (hpq (congrArg (fun u ↦ u.1.val) h).symm).elim
    · exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  · rintro ⟨⟨i, hi⟩, u⟩
    rcases (splitExchangeWallLabels_eq_active p q hpq i).mp hi with rfl | rfl
    · exact ⟨.inl u, rfl⟩
    · exact ⟨.inr u, rfl⟩

/-- The symplectic factor at an end wall acts on the original residual
axes together with the moving line. -/
def splitEndWallResidualEquiv {Z : Type} (I : J → Type) (p : J) :
    splitCoarseResidual (Z := Z) I (splitEndWallLabels p) ≃ Z ⊕ I p := by
  let a : {i // splitEndWallLabels p i = none} := ⟨p, (splitEndWallLabels_eq_none p p).mpr rfl⟩
  let lift : I p → (Σ i : {i // splitEndWallLabels p i = none}, I i.val) := fun u ↦ ⟨a, u⟩
  have hi : Function.Injective lift := fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have hs : Function.Surjective lift := by
    rintro ⟨⟨i, hi⟩, u⟩
    have h := (splitEndWallLabels_eq_none p i).mp hi
    subst i
    exact ⟨u, rfl⟩
  exact Equiv.sumCongr (Equiv.refl Z) (Equiv.ofBijective lift ⟨hi, hs⟩).symm
end Walls
end ClassicalFPP.SectionFour
