import ClassicalFPP.SectionFourMovingIntermediateParabolic
import ClassicalFPP.SectionFourTrivialCentrality
import ClassicalFPP.SectionFourTrivialMovingLevi

/-! The real intermediate flag in the enlarged trivial-line deformation. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped BigOperators

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

variable {n : ℕ}
local notation "D" => Fin n ⊕ Fin n
local notation "swt" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

/-- The intermediate flag reverses the original order inside each moving
eigenspace and preserves the order of the moving eigenspaces themselves. -/
def trivialLineIntermediateSplit (x : Fin n → ℝ) (E : Finset (Fin n)) : Fin n → ℝ :=
  fun i ↦ (1 + 2 * ∑ j, |x j|) * trivialLineMovingGrading E i - x i

private def allLinesEmbedding : Fin n ↪ centralOrdinaryLineIndices (n := n) 0 :=
  ⟨fun i ↦ ⟨Fin.cast (Nat.sub_zero n).symm i, Nat.zero_le _⟩,
    fun _ _ h ↦ Fin.ext (congrArg (fun k ↦ k.val.val) h)⟩

private theorem allLinesMovingSplit (E : Finset (Fin n)) :
    (centralMovingLineSplitFunctions (s := 0) (r := n) (by omega)
      (E.map allLinesEmbedding)).val = trivialLineMovingGrading E := by
  classical
  let h : 2 * 0 ≤ n := by omega
  funext i
  have hi : centralSplitAxis 0 h i = (allLinesEmbedding i).val := by
    apply Fin.ext
    simp [centralSplitAxis, i.isLt, allLinesEmbedding]
  change (if centralSplitAxis 0 h i ∈
      (E.map allLinesEmbedding).map ⟨Subtype.val, Subtype.val_injective⟩ then (1 : ℝ) else 0) =
        if i ∈ E then 1 else 0
  rw [hi]
  let f : centralOrdinaryLineIndices (n := n) 0 ↪ Fin (n - 0) :=
    ⟨Subtype.val, Subtype.val_injective⟩
  change (if f (allLinesEmbedding i) ∈ (E.map allLinesEmbedding).map f then (1 : ℝ) else 0) =
    if i ∈ E then 1 else 0
  simp only [Finset.mem_map' f, Finset.mem_map' allLinesEmbedding]

/-- The signed order comparison follows from the corresponding central
flag calculation applied with no paired axes in the grading coordinates. -/
theorem trivialLineIntermediate_signed_lt (x : Fin n → ℝ) (E : Finset (Fin n)) (i j : D) :
    swt (trivialLineIntermediateSplit x E) i < swt (trivialLineIntermediateSplit x E) j ↔
      swt (trivialLineMovingGrading E) i < swt (trivialLineMovingGrading E) j ∨
        swt (trivialLineMovingGrading E) i = swt (trivialLineMovingGrading E) j ∧ swt x j < swt x i := by
  let h : 2 * 0 ≤ n := by omega
  let x₀ : centralSplitFunctions 0 h := ⟨x, fun k ↦ by
    rw [centralPairedAxes_apply]
    simp [not_le_of_gt k.isLt]⟩
  have hD := centralMovingIntermediate_signed_lt h x₀ (E.map allLinesEmbedding) i j
  have hy : (centralMovingIntermediateSplit h x₀ (E.map allLinesEmbedding)).val =
      trivialLineIntermediateSplit x E := by
    funext k
    change (1 + 2 * ∑ j, |x j|) *
        (centralMovingLineSplitFunctions h (E.map allLinesEmbedding)).val k - x k = _
    rw [allLinesMovingSplit]
    rfl
  rw [hy, allLinesMovingSplit] at hD
  exact hD

/-- If the original flag refines the moving flag, the intermediate flag
has the same signed eigenspaces as the original one. -/
theorem trivialLineIntermediate_signed_eq (x : Fin n → ℝ) (E : Finset (Fin n))
    (href : ∀ i j : D, swt (trivialLineMovingGrading E) i < swt (trivialLineMovingGrading E) j →
      swt x i < swt x j) (i j : D) :
    swt (trivialLineIntermediateSplit x E) i = swt (trivialLineIntermediateSplit x E) j ↔
      swt x i = swt x j := by
  let d := trivialLineMovingGrading E
  let y := trivialLineIntermediateSplit x E
  have h (a b : D) : swt y a < swt y b ↔ swt d a < swt d b ∨ swt d a = swt d b ∧ swt x b < swt x a :=
    trivialLineIntermediate_signed_lt x E a b
  constructor
  · intro he
    have hd : swt d i = swt d j := by
      rcases lt_trichotomy (swt d i) (swt d j) with hlt | heq | hgt
      · exact ((h i j).mpr (Or.inl hlt)).ne.elim he
      · exact heq
      · exact ((h j i).mpr (Or.inl hgt)).ne.elim he.symm
    rcases lt_trichotomy (swt x i) (swt x j) with hlt | heq | hgt
    · exact ((h j i).mpr (Or.inr ⟨hd.symm, hlt⟩)).ne.elim he.symm
    · exact heq
    · exact ((h i j).mpr (Or.inr ⟨hd, hgt⟩)).ne.elim he
  · intro he
    have hd : swt d i = swt d j := by
      rcases lt_trichotomy (swt d i) (swt d j) with hlt | heq | hgt
      · exact (href i j hlt).ne.elim he
      · exact heq
      · exact (href j i hgt).ne.elim he.symm
    apply le_antisymm
    · apply le_of_not_gt
      intro hgt
      have hh := (h j i).mp hgt
      simp [hd, he] at hh
    · apply le_of_not_gt
      intro hgt
      have hh := (h i j).mp hgt
      simp [hd, he] at hh

private theorem mem_realFlag_levi (x : Fin n → ℝ) (A : Matrix.symplecticGroup (Fin n) ℝ) :
    A ∈ symplecticSplitFlagParabolic x ⊓ symplecticSplitFlagParabolic (-x) ↔
      ∀ i j, swt x i ≠ swt x j → A.val i j = 0 := by
  have hn (i : D) : swt (-x) i = -(swt x i) := by cases i <;> rfl
  change A.val.BlockTriangular (fun i ↦ -swt x i) ∧
    A.val.BlockTriangular (fun i ↦ -swt (-x) i) ↔ _
  simp only [hn, neg_neg]
  constructor
  · rintro ⟨h, h'⟩ i j hij
    rcases lt_or_gt_of_ne hij with hij | hij
    · exact h (neg_lt_neg hij)
    · exact h' hij
  · intro h
    exact ⟨fun {i j} hij ↦ h i j (ne_of_lt (neg_lt_neg_iff.mp hij)),
      fun {i j} hij ↦ h i j (ne_of_gt hij)⟩

local notation "L" => lemma47SplitLeviMatrixLie (S := ℂ)

/-- The original, intermediate, and opposite gradings have the same Levi
Lie algebra. In the intermediate grading only the order of the fine
eigenspaces changes. -/
theorem trivialLineIntermediate_levi_eq (x : Fin n → ℝ) (E : Finset (Fin n))
    (href : ∀ i j : D, swt (trivialLineMovingGrading E) i < swt (trivialLineMovingGrading E) j →
      swt x i < swt x j) :
    L (trivialLineIntermediateSplit x E) = L x ∧ L (-x) = L x := by
  constructor
  · ext X
    simp only [mem_lemma47SplitLeviMatrixLie]
    exact forall_congr' fun i ↦ forall_congr' fun j ↦
      imp_congr (not_congr (trivialLineIntermediate_signed_eq x E href i j)) Iff.rfl
  · have hn (i : D) : swt (-x) i = -(swt x i) := by cases i <;> rfl
    ext X
    simp only [mem_lemma47SplitLeviMatrixLie, hn]
    exact forall_congr' fun i ↦ forall_congr' fun j ↦ imp_congr (not_congr neg_inj) Iff.rfl

/-- The Knapp–Stein composition law on the compact spaces of algebraic
standard modules gives the decomposition through the intermediate flag. -/
theorem trivialLineLong_factor_on_algebraic_compact_space
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (x : Fin n → ℝ) (E : Finset (Fin n))
    (href : ∀ i j : D, swt (trivialLineMovingGrading E) i < swt (trivialLineMovingGrading E) j →
      swt x i < swt x j)
    (A : (Fin n → ℝ) → (Fin n → ℝ) → V →ₗ[ℂ] V)
    (hKS : ∀ a b c, L b = L a → L c = L a → A c a = (A c b).comp (A b a)) :
    let y := trivialLineIntermediateSplit x E
    A (-x) x = (A (-x) y).comp (A y x) := by
  intro y
  obtain ⟨hy, hneg⟩ := trivialLineIntermediate_levi_eq x E href
  exact hKS x y (-x) hy hneg

local notation "pLie" => lemma47OriginalSplitParabolicLie n
local notation "Φ" => symplecticComplexification (I := Fin n)

/-- The original and intermediate parabolic Lie algebras both lie in the
parabolic defined by the moving grading. -/
theorem trivialLineIntermediate_parabolics_le_movingLie (x : Fin n → ℝ) (E : Finset (Fin n))
    (href : ∀ i j : D, swt (trivialLineMovingGrading E) i < swt (trivialLineMovingGrading E) j →
      swt x i < swt x j) :
    pLie x ≤ pLie (trivialLineMovingGrading E) ∧
      pLie (trivialLineIntermediateSplit x E) ≤ pLie (trivialLineMovingGrading E) := by
  constructor
  · intro X hX i j hij
    exact hX (neg_lt_neg (href i j (neg_lt_neg_iff.mp hij)))
  · intro X hX i j hij
    exact hX (neg_lt_neg ((trivialLineIntermediate_signed_lt x E i j).mpr
      (Or.inl (neg_lt_neg_iff.mp hij))))

/-- Inside the moving Levi, the intermediate parabolic is the
restriction of the opposite of the original parabolic. -/
theorem trivialLineIntermediate_restrict_movingLevi_eq_opposite (x : Fin n → ℝ)
    (E : Finset (Fin n)) :
    (pLie (trivialLineIntermediateSplit x E)).comap (trivialLineMovingLevi E).incl =
      (pLie (-x)).comap (trivialLineMovingLevi E).incl := by
  let d := trivialLineMovingGrading E
  let y := trivialLineIntermediateSplit x E
  have hneg (i : D) : swt (-x) i = -swt x i := by cases i <;> rfl
  have hlt (i j : D) (he : swt d i = swt d j) : swt y i < swt y j ↔ swt (-x) i < swt (-x) j := by
    rw [hneg, hneg, neg_lt_neg_iff, trivialLineIntermediate_signed_lt]
    simp [d, he]
  ext X
  change ((Φ) X.val).val.BlockTriangular (fun i ↦ -swt y i) ↔
    ((Φ) X.val).val.BlockTriangular (fun i ↦ -swt (-x) i)
  have hsupp : ∀ i j, swt d i ≠ swt d j → ((Φ) X.val).val i j = 0 :=
    (mem_lemma47SplitLeviMatrixLie d ((Φ) X.val)).mp X.property
  constructor
  · intro h i j hij
    by_cases he : swt d i = swt d j
    · exact h (neg_lt_neg ((hlt i j he).mpr (neg_lt_neg_iff.mp hij)))
    · exact hsupp i j he
  · intro h i j hij
    by_cases he : swt d i = swt d j
    · exact h (neg_lt_neg ((hlt i j he).mp (neg_lt_neg_iff.mp hij)))
    · exact hsupp i j he

/-- The actual real intermediate parabolic contains the original
block-diagonal Levi, including every component. -/
theorem trivialLineIntermediate_realLevi_eq (x : Fin n → ℝ) (E : Finset (Fin n))
    (href : ∀ i j : D, swt (trivialLineMovingGrading E) i < swt (trivialLineMovingGrading E) j →
      swt x i < swt x j) :
    let y := trivialLineIntermediateSplit x E
    symplecticSplitFlagParabolic y ⊓ symplecticSplitFlagParabolic (-y) =
      symplecticSplitFlagParabolic x ⊓ symplecticSplitFlagParabolic (-x) := by
  intro y
  ext A
  rw [mem_realFlag_levi, mem_realFlag_levi]
  exact ⟨fun h i j hij ↦ h i j (fun he ↦ hij ((trivialLineIntermediate_signed_eq x E href i j).mp he)),
    fun h i j hij ↦ h i j (fun he ↦ hij ((trivialLineIntermediate_signed_eq x E href i j).mpr he))⟩

/-- The intermediate flag refines the moving flag as a real parabolic subgroup. -/
theorem trivialLineIntermediate_le_movingParabolic (x : Fin n → ℝ) (E : Finset (Fin n)) :
    symplecticSplitFlagParabolic (trivialLineIntermediateSplit x E) ≤
      symplecticSplitFlagParabolic (trivialLineMovingGrading E) := by
  intro g hg
  change g.val.BlockTriangular (fun i ↦ -swt (trivialLineMovingGrading E) i)
  intro i j hij
  apply hg
  exact neg_lt_neg ((trivialLineIntermediate_signed_lt x E i j).mpr (Or.inl (neg_lt_neg_iff.mp hij)))

/-- Each positive root of the finer flag is crossed in exactly one step.
The first step crosses the zero-grade roots. The complementary step
crosses the positive-grade roots. -/
theorem trivialLineIntermediate_crossings (x : Fin n → ℝ) (E : Finset (Fin n))
    (href : ∀ i j : D, swt (trivialLineMovingGrading E) i < swt (trivialLineMovingGrading E) j →
      swt x i < swt x j) (i j : D) (hij : swt x i < swt x j) :
    let y := trivialLineIntermediateSplit x E
    (swt y j < swt y i ↔ swt (trivialLineMovingGrading E) i = swt (trivialLineMovingGrading E) j) ∧
    (swt y i < swt y j ↔ swt (trivialLineMovingGrading E) i < swt (trivialLineMovingGrading E) j) := by
  have hd : ¬ swt (trivialLineMovingGrading E) j < swt (trivialLineMovingGrading E) i :=
    fun h ↦ (not_lt_of_gt hij) (href j i h)
  constructor
  · rw [trivialLineIntermediate_signed_lt, or_iff_right hd, and_iff_left hij]
    exact eq_comm
  · rw [trivialLineIntermediate_signed_lt]
    simp [not_lt_of_gt hij]

/-- The normalized long operator factors through the actual intermediate
flag by the assumed Knapp–Stein composition law for associated flags.
The target flag is the first argument of `A`. -/
theorem trivialLineLong_factor_of_knappStein {V : Type*} [AddCommGroup V] [Module ℂ V]
    (x : Fin n → ℝ) (E : Finset (Fin n))
    (href : ∀ i j : D, swt (trivialLineMovingGrading E) i < swt (trivialLineMovingGrading E) j →
      swt x i < swt x j)
    (A : (Fin n → ℝ) → (Fin n → ℝ) → V →ₗ[ℂ] V)
    (hKS : ∀ a b c : Fin n → ℝ,
      (symplecticSplitFlagParabolic b ⊓ symplecticSplitFlagParabolic (-b) =
        symplecticSplitFlagParabolic a ⊓ symplecticSplitFlagParabolic (-a)) →
      (symplecticSplitFlagParabolic c ⊓ symplecticSplitFlagParabolic (-c) =
        symplecticSplitFlagParabolic a ⊓ symplecticSplitFlagParabolic (-a)) →
      A c a = (A c b).comp (A b a)) :
    let y := trivialLineIntermediateSplit x E
    A (-x) x = (A (-x) y).comp (A y x) := by
  intro y
  apply hKS
  · exact trivialLineIntermediate_realLevi_eq x E href
  · rw [neg_neg, inf_comm]

/-- A regular flag for the enlarged inducing blocks can be chosen to
refine the moving flag. The order of the remaining blocks is arbitrary. -/
theorem exists_plateauTrivialLine_refining_splitGrading {m R l b : ℕ}
    (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R l b) ≃ Fin n) (S : Finset (Fin b)) :
    ∃ d : Lemma47SplitBlock R l b → ℝ, (∀ i, 0 < d i) ∧ Function.Injective d ∧
      ∀ i j : D,
        swt (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) i <
          swt (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) j →
        swt (lemma47SplitAxis (@lemma47SplitBlockAxes R l b) e d) i <
          swt (lemma47SplitAxis (@lemma47SplitBlockAxes R l b) e d) j := by
  classical
  let J := Lemma47SplitBlock R l b
  let I := @lemma47SplitBlockAxes R l b
  let order := Fintype.equivFin J
  let M : Finset J := S.image (fun a ↦ .inr (.inr a))
  let key (j : J) : ℕ := (order j).val + 1 + if j ∈ M then Fintype.card J else 0
  let d (j : J) : ℝ := key j
  have hd (j : J) : 0 < d j := by
    dsimp [d]
    exact_mod_cast (show 0 < key j by unfold key; omega)
  have horder (i j : J) (hi : i ∈ M) (hj : j ∉ M) : d j < d i := by
    have h := (order j).isLt
    dsimp [d]
    exact_mod_cast (show key j < key i by unfold key; rw [if_neg hj, if_pos hi]; omega)
  have hinj : Function.Injective d := by
    intro i j h
    have hkey : key i = key j := by
      dsimp [d] at h
      exact_mod_cast h
    by_cases hi : i ∈ M <;> by_cases hj : j ∈ M
    · apply order.injective
      apply Fin.ext
      simpa [key, hi, hj] using hkey
    · exact ((horder i j hi hj).ne h.symm).elim
    · exact ((horder j i hj hi).ne h).elim
    · apply order.injective
      apply Fin.ext
      simpa [key, hi, hj] using hkey
  refine ⟨d, hd, hinj, ?_⟩
  let x := lemma47SplitAxis I e d
  let E := S.map (plateauTrivialLineAxis e)
  have hx (a : Fin m ⊕ Sigma I) :
      x (e a) = Sum.elim (fun _ : Fin m ↦ (0 : ℝ)) (fun z : Sigma I ↦ d z.1) a :=
    congrArg _ (e.symm_apply_apply a)
  apply trivialLineMovingGrading_signed_lt x E
  · intro i
    obtain ⟨a, rfl⟩ := e.surjective i
    rcases a with a | a
    · rw [hx]; exact le_rfl
    · rw [hx]; exact (hd a.1).le
  · intro i hi
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hi
    change 0 < x (e (.inr ⟨.inr (.inr a), 0⟩))
    rw [hx]; exact hd (.inr (.inr a))
  · intro i hi j hj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi
    change x j < x (e (.inr ⟨.inr (.inr a), 0⟩))
    have hMa : (.inr (.inr a) : J) ∈ M := Finset.mem_image_of_mem _ ha
    obtain ⟨u, rfl⟩ := e.surjective j
    rcases u with u | ⟨q, a'⟩
    · rw [hx, hx]; exact hd (.inr (.inr a))
    · have hq : q ∉ M := by
        intro hq
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hq
        have he : a' = (0 : Fin 1) := Subsingleton.elim _ _
        subst a'
        exact hj (Finset.mem_map_of_mem _ hc)
      rw [hx, hx]; exact horder (.inr (.inr a)) q hMa hq

end ClassicalFPP.SectionFour
