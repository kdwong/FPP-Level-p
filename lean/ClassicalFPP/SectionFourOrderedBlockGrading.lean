import ClassicalFPP.SectionFourTrivialPrescribedWallParameters

/-! Choice of an ordered fine flag for a singular real parameter. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 400000

namespace ClassicalFPP.SectionFour

open WallGradeLabel ComplementaryRootSignature

variable {n m R j b : ℕ}

local notation "J" => Lemma47SplitBlock R j b
local notation "I" => (@lemma47SplitBlockAxes R j b)
local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "line" i:max => (Sum.inr (Sum.inr i) : J)
local notation "axes" e:max S:max => (Finset.map (plateauTrivialLineAxis e) S)
local notation "slopes" e:max S:max => (trivialLineMovingGrading (axes e S))
local notation "moving" S:max => (prescribedWallMovingBlocks (R := R) (j := j) S)

/-- A positive regular grading refining the weak order of a real
parameter. Break equalities by a fixed enumeration of the blocks. -/
theorem exists_positive_order_refinement {B : Type} [Fintype B] (u : B → ℝ) :
    ∃ d : B → ℝ, (∀ i, 0 < d i) ∧ Function.Injective d ∧
      ∀ i j, u i < u j → d i < d j := by
  classical
  let e := Fintype.equivFin B
  let f (i : B) := toLex (u i, e i)
  let S (i : B) := Finset.univ.filter (fun j ↦ f j < f i)
  let d (i : B) := ((S i).card : ℝ) + 1
  have hs (i j : B) (h : f i < f j) : d i < d j := by
    have hh : S i ⊂ S j := by
      constructor
      · intro k hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hk).2 h⟩
      · intro he
        exact lt_irrefl _ (Finset.mem_filter.mp
          (he (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))).2
    exact add_lt_add_left (Nat.cast_lt.mpr (Finset.card_lt_card hh)) _
  refine ⟨d, fun i ↦ by unfold d; positivity, ?_, fun i j h ↦ hs i j (Prod.Lex.left _ _ h)⟩
  intro i j hij
  rcases lt_trichotomy (f i) (f j) with h|h|h
  · exact False.elim ((hs i j h).ne hij)
  · exact e.injective (congrArg Prod.snd (toLex.injective h))
  · exact False.elim ((hs j i h).ne hij.symm)

/-- The real exponent is dominant for a positive grading refining
the order of the nonnegative block exponents, including zero. -/
theorem splitAxis_dominant (e : Fin m ⊕ Sigma I ≃ Fin n)
    {d u : J → ℝ} (hd : ∀ i, 0 < d i) (hu : ∀ i, 0 ≤ u i)
    (ho : ∀ i j, u i < u j → d i < d j) (a c : Ax)
    (h : w (lemma47SplitAxis I e d) a < w (lemma47SplitAxis I e d) c) :
    w (lemma47SplitAxis I e u) a ≤ w (lemma47SplitAxis I e u) c := by
  have hle (i j : J) (hlt : d i < d j) : u i ≤ u j :=
    le_of_not_gt (fun hh ↦ (ho _ _ hh).not_ge hlt.le)
  rw [← signedBlockGradeForm_apply, ← signedBlockGradeForm_apply,
    ← prescribedWallLabel_gradeForm, ← prescribedWallLabel_gradeForm] at h ⊢
  revert h
  cases prescribedWallLabel e a <;> cases prescribedWallLabel e c <;> intro h <;>
    simp only [gradeForm, LinearMap.zero_apply, LinearMap.proj_apply, LinearMap.neg_apply,
      neg_lt_neg_iff, neg_le_neg_iff, neg_nonpos, neg_pos] at h ⊢
  all_goals first | exact (lt_irrefl _ h).elim | exact hle _ _ h | exact hu _ |
    exact (neg_nonpos.mpr (hu _)).trans (hu _) |
    exact (h.not_ge (hd _).le).elim | exact (h.not_ge ((neg_nonpos.mpr (hd _).le).trans (hd _).le)).elim

/-- If each moving block is above each fixed block, the fine
grading refines the parabolic of the moving determinant. -/
theorem splitAxis_refines_moving (e : Fin m ⊕ Sigma I ≃ Fin n)
    (S : Finset (Fin b)) {d : J → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hpos : ∀ i ∈ moving S, 0 < d i)
    (hord : ∀ i ∉ moving S, ∀ j ∈ moving S, d i < d j)
    (a c : Ax) (h : w (slopes e S) a < w (slopes e S) c) :
    w (lemma47SplitAxis I e d) a < w (lemma47SplitAxis I e d) c := by
  rw [← prescribedWallLabel_movingGrade, ← prescribedWallLabel_movingGrade] at h
  rw [← signedBlockGradeForm_apply, ← signedBlockGradeForm_apply,
    ← prescribedWallLabel_gradeForm, ← prescribedWallLabel_gradeForm]
  revert h
  cases prescribedWallLabel e a <;> cases prescribedWallLabel e c <;> intro h <;>
    simp only [gradeForm, LinearMap.zero_apply, LinearMap.proj_apply, LinearMap.neg_apply,
      neg_lt_neg_iff, neg_lt_zero, movingGrade] at h ⊢
  all_goals try split_ifs at h
  all_goals first | (solve | norm_num at h) | exact hpos _ (by assumption) |
    exact hord _ (by assumption) _ (by assumption) |
    exact lt_of_lt_of_le (neg_neg_of_pos (hpos _ (by assumption))) (hd _) |
    exact lt_of_le_of_lt (neg_nonpos.mpr (hd _)) (hpos _ (by assumption))

/-- In the nonnegative Weyl chamber the strict inequalities of the
moving grading imply strict inequalities of the actual parameter. -/
theorem trivialLine_refines_moving_of_gap (e : Fin m ⊕ Sigma I ≃ Fin n)
    (S : Finset (Fin b)) (k : Fin R → ℕ) (hk : ∀ i, 2 ≤ k i)
    (t : J → ℂ) (ht : ∀ i, 0 ≤ (t i).re)
    (ℓ h : ℝ) (hℓ : 0 ≤ ℓ) (hgap : ℓ + 1 < h)
    (hmoving : ∀ i ∈ S, h ≤ (t (line i)).re)
    (hplane : ∀ i, |(t (.inl i)).re| + ((k i : ℝ) - 1) / 2 ≤ ℓ)
    (hsign : ∀ i, |(t (.inr (.inl i))).re| ≤ ℓ)
    (hfixed : ∀ i ∉ S, |(t (line i)).re| ≤ ℓ) :
    ∀ a c : Ax, w (slopes e S) a < w (slopes e S) c →
      w (lemma47SplitAxis I e (fun i ↦ (t i).re)) a <
        w (lemma47SplitAxis I e (fun i ↦ (t i).re)) c := by
  have hi (i : J) (hm : i ∈ moving S) : h ≤ (t i).re := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hm
    exact hmoving a ha
  have hj (i : J) (hm : i ∉ moving S) : (t i).re ≤ ℓ := by
    rcases i with i | i | i
    · have hk' : 2 ≤ (k i : ℝ) := by exact_mod_cast hk i
      linarith [hplane i, le_abs_self (t (.inl i)).re]
    · exact (le_abs_self _).trans (hsign i)
    · exact (le_abs_self _).trans (hfixed i (fun he ↦ hm (Finset.mem_image.mpr ⟨i, he, rfl⟩)))
  exact splitAxis_refines_moving e S ht
    (fun i hmi ↦ lt_of_lt_of_le (by linarith : 0 < h) (hi i hmi))
    (fun i hmi j hmj ↦ lt_of_le_of_lt (hj i hmi) (lt_of_lt_of_le (by linarith : ℓ < h) (hi j hmj)))

/-- Signed diagonal weights of the full parameter along the ray. -/
theorem trivialLine_ray_weight (e : Fin m ⊕ Sigma I ≃ Fin n)
    (S : Finset (Fin b)) (t : J → ℂ) (v : ℝ) (a : Ax) :
    w (lemma47SplitAxis I e (fun i ↦ (plateauTrivialLineParameters S t (v : ℂ) i).re)) a =
      w (lemma47SplitAxis I e (fun i ↦ (t i).re)) a + v * w (slopes e S) a := by
  rw [← prescribedWallLabel_movingGrade, ← signedBlockGradeForm_apply,
      ← signedBlockGradeForm_apply, ← prescribedWallLabel_gradeForm]
  cases prescribedWallLabel e a with
  | zero => simp [gradeForm, movingGrade]
  | positive i | negative i =>
    rcases i with i | i | i <;> simp [gradeForm, movingGrade, plateauTrivialLineParameters_re,
      prescribedWallMovingBlocks] <;> split_ifs <;> ring

/-- A weak order is unchanged by motion within its closed chamber.
The initial refinement prevents a tied exponent from splitting. -/
theorem signed_order_along_ray (x y z : Ax → ℝ)
    (href : ∀ a c, y a < y c → x a < x c) (v : ℝ) (hv : 0 ≤ v)
    (h : ∀ a, z a = x a + v * y a) (a c : Ax) :
    x a < x c ↔ z a < z c := by
  rw [h, h]
  constructor
  · intro hlt
    have hle := le_of_not_gt (fun hn ↦ hlt.not_ge (href _ _ hn).le)
    exact add_lt_add_of_lt_of_le hlt (mul_le_mul_of_nonneg_left hle hv)
  · intro hlt
    by_contra! hn
    have hle := le_of_not_gt (fun h' ↦ hn.not_gt (href _ _ h'))
    exact hlt.not_ge (add_le_add hn (mul_le_mul_of_nonneg_left hle hv))

end ClassicalFPP.SectionFour
