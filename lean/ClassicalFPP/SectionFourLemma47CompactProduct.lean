import ClassicalFPP.SectionFourLemma47CompactGeometry

/-! The product coordinates on the original compact centralizer for the
enlarged real symplectic datum. -/

noncomputable section

open Matrix Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 550000

namespace ClassicalFPP.SectionFour

/-- The inclusion of the real orthogonal group in the complex unitary group. -/
def lemma47OrthogonalToUnitary {I : Type*} [Fintype I] [DecidableEq I] :
    Matrix.orthogonalGroup I ℝ →* Matrix.unitaryGroup I ℂ where
  toFun B := ⟨B.val.map Complex.ofReal, by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    have hstar : star (B.val.map Complex.ofReal) = B.val.transpose.map Complex.ofReal := by
      ext i j
      simp
    let a : Matrix I I ℝ →+* Matrix I I ℂ := Complex.ofRealHom.mapMatrix
    change star (a B.val) * a B.val = 1
    rw [show star (a B.val) = a B.val.transpose from hstar,
      ← map_mul, (Matrix.mem_orthogonalGroup_iff' _ _).mp B.property, map_one]⟩
  map_one' := Subtype.ext (map_one Complex.ofRealHom.mapMatrix)
  map_mul' A B := Subtype.ext (map_mul Complex.ofRealHom.mapMatrix A.val B.val)

theorem lemma47OrthogonalToUnitary_injective {I : Type*} [Fintype I] [DecidableEq I] :
    Function.Injective (lemma47OrthogonalToUnitary (I := I)) := by
  intro A B h
  apply Subtype.ext
  exact Matrix.map_injective Complex.ofReal_injective (congrArg Subtype.val h)

/-- A unitary matrix belongs to the image of the orthogonal group if and
only if all its entries are real. -/
theorem lemma47_mem_orthogonal_range_iff {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix.unitaryGroup I ℂ) :
    U ∈ (lemma47OrthogonalToUnitary (I := I)).range ↔ ∀ i j, (U.val i j).im = 0 := by
  constructor
  · rintro ⟨B, rfl⟩ i j
    exact Complex.ofReal_im _
  · intro hreal
    refine ⟨⟨U.val.map Complex.re, lemma47_real_unitary_block_orthogonal U hreal⟩, ?_⟩
    apply Subtype.ext
    ext i j
    apply Complex.ext <;> simp [lemma47OrthogonalToUnitary, hreal]

/-- A split block contributes an orthogonal factor when its split value
is nonzero, and a full unitary factor when the value is zero. -/
def lemma47SplitCompactFactor (I : Type*) [Fintype I] [DecidableEq I] (a : ℝ) :
    Subgroup (Matrix.unitaryGroup I ℂ) := by
  classical
  exact if a = 0 then ⊤ else (lemma47OrthogonalToUnitary (I := I)).range

private theorem mem_splitCompactFactor {I : Type*} [Fintype I] [DecidableEq I]
    (a : ℝ) (U : Matrix.unitaryGroup I ℂ) :
    U ∈ lemma47SplitCompactFactor I a ↔ (a ≠ 0 → ∀ i j, (U.val i j).im = 0) := by
  by_cases h : a = 0
  · simp [lemma47SplitCompactFactor, h]
  · simp only [lemma47SplitCompactFactor, ne_eq, h, not_false_eq_true, true_implies]
    exact lemma47_mem_orthogonal_range_iff U

variable {J : Type*} [Fintype J] [DecidableEq J]
  (I : J → Type*) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]

local notation "K" => symplecticOrthogonalSubgroup (Sigma I)

private def splitWeights (d : J → ℝ) : Sigma I ⊕ Sigma I → ℝ :=
  OrdinaryInduction.splitDiagonalWeights (R := ℝ) (fun i : Sigma I ↦ d i.1)

private def splitElement (d : J → ℝ) : Matrix (Sigma I ⊕ Sigma I) (Sigma I ⊕ Sigma I) ℝ :=
  Matrix.diagonal (splitWeights I d)

/-- The real symplectic subgroup preserving the descending flag of
a split diagonal on the defining representation. -/
def symplecticSplitFlagParabolic {A : Type*} [Fintype A] [DecidableEq A]
    (d : A → ℝ) : Subgroup (Matrix.symplecticGroup A ℝ) where
  carrier := {g | g.val.BlockTriangular
    (fun i ↦ -OrdinaryInduction.splitDiagonalWeights (R := ℝ) d i)}
  one_mem' := Matrix.blockTriangular_one
  mul_mem' := fun ha hb ↦ ha.mul hb
  inv_mem' := by
    intro g hg
    let u := ((Matrix.symplecticGroup A ℝ).subtype.toHomUnits) g
    let : Invertible g.val := u.invertible
    change ((u⁻¹).val).BlockTriangular
      (fun i ↦ -OrdinaryInduction.splitDiagonalWeights (R := ℝ) d i)
    rw [Matrix.coe_units_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular hg

/-- The real parabolic preserving the descending flag of the split
diagonal. Its defining matrices preserve every sum of eigenspaces
whose eigenvalues are at least a fixed real threshold. -/
def lemma47SplitFlagParabolic (d : J → ℝ) : Subgroup (Matrix.symplecticGroup (Sigma I) ℝ) :=
  symplecticSplitFlagParabolic (fun i : Sigma I ↦ d i.1)

/-- The subgroup of the original maximal compact group that commutes
with the chosen split diagonal. -/
def lemma47ActualCompactCentralizer (d : J → ℝ) : Subgroup K where
  carrier := {g | Commute g.val.val (splitElement I d)}
  one_mem' := Commute.one_left _
  mul_mem' := fun ha hb ↦ ha.mul_left hb
  inv_mem' := by
    intro g hg
    let u := (((Matrix.symplecticGroup (Sigma I) ℝ).subtype).toHomUnits) g.val
    have hu : Commute (u : Matrix (Sigma I ⊕ Sigma I) (Sigma I ⊕ Sigma I) ℝ)
        (splitElement I d) := hg
    exact hu.units_inv_left

/-- A compact element of the real symplectic parabolic preserves each
split eigenspace. Thus its compact intersection is the compact
centralizer of the split diagonal. -/
theorem lemma47_compact_parabolic_intersection (d : J → ℝ) :
    (lemma47SplitFlagParabolic I d).comap (symplecticOrthogonalSubgroup (Sigma I)).subtype =
      lemma47ActualCompactCentralizer I d := by
  ext g
  let w := splitWeights I d
  let X := g.val.val
  change X.BlockTriangular (fun i ↦ -w i) ↔ Commute X (Matrix.diagonal w)
  have hc : Commute X (Matrix.diagonal w) ↔ ∀ i j, w i ≠ w j → X i j = 0 := by
    constructor
    · intro h i j hij
      have he := congrArg (fun A : Matrix (Sigma I ⊕ Sigma I) (Sigma I ⊕ Sigma I) ℝ ↦
        A i j) h.eq
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
      have hz : X i j * (w j - w i) = 0 := by
        rw [mul_sub, he, mul_comm (w i), sub_self]
      exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hij.symm)
    · intro h
      apply Matrix.ext
      intro i j
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases hij : w i = w j
      · rw [hij, mul_comm]
      · rw [h i j hij, zero_mul, mul_zero]
  rw [hc]
  constructor
  · intro hg
    let u := ((Matrix.symplecticGroup (Sigma I) ℝ).subtype.toHomUnits) g.val
    let : Invertible X := u.invertible
    have hinv := Matrix.blockTriangular_inv_of_blockTriangular hg
    have horth : X.transpose * X = 1 :=
      (Matrix.mem_orthogonalGroup_iff' _ _).mp g.property
    rw [Matrix.inv_eq_left_inv horth] at hinv
    intro i j hne
    rcases lt_or_gt_of_ne hne with hij | hij
    · exact hg (show -w j < -w i by linarith)
    · exact hinv (i := j) (j := i) (show -w i < -w j by linarith)
  · intro h i j hij
    apply h i j
    intro he
    change -w j < -w i at hij
    rw [he] at hij
    exact lt_irrefl _ hij

private def unitaryBlocks (B : ∀ j, Matrix.unitaryGroup (I j) ℂ) :
    Matrix.unitaryGroup (Sigma I) ℂ :=
  ⟨Matrix.blockDiagonal' (fun j ↦ (B j).val), by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [Matrix.star_eq_conjTranspose, Matrix.blockDiagonal'_conjTranspose,
      ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_one]
    congr 1
    funext j
    change (B j).val.conjTranspose * (B j).val = 1
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp (B j).property⟩

private def realifyUnitary : Matrix.unitaryGroup (Sigma I) ℂ →* K where
  toFun U :=
    let X := complexMatrixRealification U.val
    have horth : X.transpose * X = 1 := by
      dsimp [X]
      rw [← complexMatrixRealification_star, ← map_mul,
        Matrix.mem_unitaryGroup_iff'.mp U.property, map_one]
    have hs : X ∈ Matrix.symplecticGroup (Sigma I) ℝ := by
      rw [SymplecticGroup.mem_iff', mul_assoc,
        ← (complexMatrixRealification_commute_J U.val).eq, ← mul_assoc, horth, one_mul]
    ⟨⟨X, hs⟩, (Matrix.mem_orthogonalGroup_iff' _ _).mpr horth⟩
  map_one' := Subtype.ext (Subtype.ext (map_one complexMatrixRealification))
  map_mul' A B := Subtype.ext (Subtype.ext (map_mul complexMatrixRealification A.val B.val))

local notation "κ" => realifyUnitary I
local notation "BGrp" d => (∀ j, lemma47SplitCompactFactor (I j) (d j))

private def blocksToCompactCentralizer (d : J → ℝ) (hd : ∀ j, 0 ≤ d j)
    (hinj : Function.Injective d) :
    (BGrp d) →* lemma47ActualCompactCentralizer I d where
  toFun B :=
    let U := unitaryBlocks I (fun j ↦ (B j).val)
    ⟨κ U, (lemma47_actual_compact_split_blocks I d hd hinj (κ U)).mpr
      ⟨fun j ↦ (B j).val, rfl,
        fun j ↦ (mem_splitCompactFactor (d j) (B j).val).mp (B j).property⟩⟩
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    change complexMatrixRealification (Matrix.blockDiagonal' (1 :
      ∀ j, Matrix (I j) (I j) ℂ)) = 1
    rw [Matrix.blockDiagonal'_one, map_one]
  map_mul' A B := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    let a : ∀ j, Matrix (I j) (I j) ℂ := fun j ↦ (A j).val.val
    let b : ∀ j, Matrix (I j) (I j) ℂ := fun j ↦ (B j).val.val
    change complexMatrixRealification (Matrix.blockDiagonal' (fun j ↦ a j * b j)) =
      complexMatrixRealification (Matrix.blockDiagonal' a) *
        complexMatrixRealification (Matrix.blockDiagonal' b)
    rw [Matrix.blockDiagonal'_mul, map_mul]

/-- The original compact centralizer is the product of the orthogonal
factors on the nonzero split blocks and the unitary factor at zero. -/
def lemma47ActualCompactCentralizerEquiv (d : J → ℝ) (hd : ∀ j, 0 ≤ d j)
    (hinj : Function.Injective d) :
    (BGrp d) ≃* lemma47ActualCompactCentralizer I d := by
  let f := blocksToCompactCentralizer I d hd hinj
  apply MulEquiv.ofBijective f
  constructor
  · intro A B h
    have he := congrArg (fun g : lemma47ActualCompactCentralizer I d ↦ g.val.val.val) h
    have hu := complexMatrixRealification_injective he
    change Matrix.blockDiagonal' (fun j ↦ (A j).val.val) =
      Matrix.blockDiagonal' (fun j ↦ (B j).val.val) at hu
    have hb := Matrix.blockDiagonal'_inj.mp hu
    funext j
    exact Subtype.ext (Subtype.ext (congrFun hb j))
  · intro g
    obtain ⟨B, hB, hr⟩ :=
      (lemma47_actual_compact_split_blocks I d hd hinj g.val).mp g.property
    refine ⟨fun j ↦ ⟨B j, (mem_splitCompactFactor (d j) (B j)).mpr (hr j)⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact hB.symm

@[simp] theorem lemma47ActualCompactCentralizerEquiv_matrix
    (d : J → ℝ) (hd : ∀ j, 0 ≤ d j) (hinj : Function.Injective d) (B : BGrp d) :
    (lemma47ActualCompactCentralizerEquiv I d hd hinj B).val.val.val =
      complexMatrixRealification (Matrix.blockDiagonal' (fun j ↦ (B j).val.val)) := rfl

end ClassicalFPP.SectionFour
