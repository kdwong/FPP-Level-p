import ClassicalFPP.SymplecticCutoffCentralizer
import ClassicalFPP.SplitCompactCentralizer

/-! The full Levi of the split parabolic in Lemma 4.7. -/

noncomputable section
open Matrix

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {Z J S : Type*} [Fintype Z] [DecidableEq Z] [Fintype J] [DecidableEq J]
  [CommRing S] [Algebra ℝ S]
  (I : J → Type*) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]

local notation "Pos" => Sigma I
local notation "Axes" => Z ⊕ Pos
local notation "Idx" => Axes ⊕ Axes
local notation "Mat" => Matrix Idx Idx S
local notation "E" => SectionFive.quaternionicCompactBlockCoordinatesRing Z Pos S

/-- The split diagonal is zero on the residual symplectic axes and has
opposite signs on the two copies of each positive block. -/
def lemma47LeviSplitWeights (d : J → ℝ) : Idx → ℝ :=
  OrdinaryInduction.splitDiagonalWeights (R := ℝ)
    (Sum.elim (fun _ : Z ↦ 0) (fun i : Pos ↦ d i.1))

/-- Centralizing the finer split diagonal implies centralizing the
diagonal which distinguishes the zero and signed nonzero axes. -/
private theorem commutes_cutoff_of_commutes_split
    (d : J → ℝ) (hd : ∀ j, 0 < d j) (X : Mat)
    (hX : Commute X (Matrix.diagonal (fun i ↦ algebraMap ℝ S
      (lemma47LeviSplitWeights (Z := Z) I d i)))) :
    Commute X (Matrix.diagonal (fun i ↦ algebraMap ℝ S
      (symplecticCutoffCoordinates (Z := Z) (N := Pos) i))) := by
  have hs := (commute_realDiagonal_iff_support _ X).mp hX
  apply (commute_realDiagonal_iff_support _ X).mpr
  rintro ((i | i) | (i | i)) ((j | j) | (j | j)) hij <;>
    apply hs <;>
    simp only [symplecticCutoffCoordinates, Sum.elim_inl, Sum.elim_inr] at hij <;>
    simp only [lemma47LeviSplitWeights, OrdinaryInduction.splitDiagonalWeights,
      Sum.elim_inl, Sum.elim_inr, Algebra.algebraMap_self_apply] <;>
    first | contradiction | linarith [hd i.1] | linarith [hd j.1] |
      linarith [hd i.1, hd j.1]

/-- A symplectic matrix centralizing the split diagonal decomposes into
a symplectic matrix on its zero eigenspace and one general linear matrix
on each positive eigenspace. Its negative blocks are the corresponding
inverse transposes. This holds over every real algebra. -/
theorem lemma47_levi_split_decomposition (d : J → ℝ)
    (hd : ∀ j, 0 < d j) (hinj : Function.Injective d) (X : Mat)
    (hX : X ∈ Matrix.symplecticGroup Axes S)
    (hc : Commute X (Matrix.diagonal (fun i ↦
      algebraMap ℝ S (lemma47LeviSplitWeights (Z := Z) I d i)))) :
    ∃ (A : Matrix.symplecticGroup Z S) (g : ∀ j, Matrix.GeneralLinearGroup (I j) S),
      E X = Matrix.fromBlocks A.val 0 0
        (Matrix.fromBlocks (Matrix.blockDiagonal' (fun j ↦ (g j).val)) 0 0
          (Matrix.blockDiagonal' (fun j ↦ ((g j)⁻¹).val.transpose))) := by
  obtain ⟨A, G, hG⟩ := symplectic_cutoff_centralizer_decomposition X hX
    (commutes_cutoff_of_commutes_split I d hd X hc)
  have hx := (commute_realDiagonal_iff_support _ X).mp hc
  have he : E X = Matrix.fromBlocks A.val 0 0 (Matrix.fromBlocks G.val 0 0 (G⁻¹).val.transpose) :=
    (congrArg E hG).trans ((E).apply_symm_apply _)
  have hup (i j : Pos) (hij : i.1 ≠ j.1) : G.val i j = 0 := by
    have h := hx (.inl (.inr i)) (.inl (.inr j))
      (show d i.1 ≠ d j.1 from fun hd₀ ↦ hij (hinj hd₀))
    have hm := congrArg (fun Y : Matrix ((Z ⊕ Z) ⊕ (Pos ⊕ Pos))
      ((Z ⊕ Z) ⊕ (Pos ⊕ Pos)) S ↦ Y (.inr (.inl i)) (.inr (.inl j))) he
    exact hm.symm.trans h
  have hlow (i j : Pos) (hij : i.1 ≠ j.1) : (G⁻¹).val i j = 0 := by
    have h := hx (.inr (.inr j)) (.inr (.inr i))
      (show -d j.1 ≠ -d i.1 from fun hd₀ ↦ hij.symm (hinj (neg_injective hd₀)))
    have hm := congrArg (fun Y : Matrix ((Z ⊕ Z) ⊕ (Pos ⊕ Pos))
      ((Z ⊕ Z) ⊕ (Pos ⊕ Pos)) S ↦ Y (.inr (.inr j)) (.inr (.inr i))) he
    exact hm.symm.trans h
  let F (j : J) : Matrix (I j) (I j) S := fun u v ↦ G.val ⟨j, u⟩ ⟨j, v⟩
  let H (j : J) : Matrix (I j) (I j) S := fun u v ↦ (G⁻¹).val ⟨j, u⟩ ⟨j, v⟩
  have hF : G.val = Matrix.blockDiagonal' F := by
    ext ⟨i, u⟩ ⟨j, v⟩
    by_cases h : i = j
    · subst j
      rw [Matrix.blockDiagonal'_apply_eq]
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
      exact hup _ _ h
  have hH : (G⁻¹).val = Matrix.blockDiagonal' H := by
    ext ⟨i, u⟩ ⟨j, v⟩
    by_cases h : i = j
    · subst j
      rw [Matrix.blockDiagonal'_apply_eq]
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
      exact hlow _ _ h
  have hprod : ∀ j, F j * H j = 1 := by
    have h := G.mul_inv
    rw [hF, hH, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_one,
      Matrix.blockDiagonal'_inj] at h
    exact congrFun h
  have hprod' : ∀ j, H j * F j = 1 := by
    have h := G.inv_mul
    rw [hF, hH, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_one,
      Matrix.blockDiagonal'_inj] at h
    exact congrFun h
  let U (j : J) : Matrix.GeneralLinearGroup (I j) S :=
    ⟨F j, H j, hprod j, hprod' j⟩
  refine ⟨A, U, ?_⟩
  rw [he, hF, hH, Matrix.blockDiagonal'_transpose]
  rfl

local notation "Sp" => Matrix.symplecticGroup Axes S

/-- The Levi subgroup of the split flag parabolic, realized as the
centralizer of the split element in the symplectic group. -/
def lemma47SplitLevi (d : J → ℝ) : Subgroup Sp where
  carrier := {g | Commute g.val (Matrix.diagonal (fun i ↦ algebraMap ℝ S
    (lemma47LeviSplitWeights (Z := Z) I d i)))}
  one_mem' := Commute.one_left _
  mul_mem' := fun a b ↦ a.mul_left b
  inv_mem' := by
    intro g hg
    let u := (Sp).subtype.toHomUnits g
    have hu : Commute (u : Mat) (Matrix.diagonal (fun i ↦ algebraMap ℝ S
        (lemma47LeviSplitWeights (Z := Z) I d i))) := hg
    exact hu.units_inv_left

private def splitLeviBlockMatrix
    (g : ∀ j, Matrix.GeneralLinearGroup (I j) S) :
    Matrix (Pos ⊕ Pos) (Pos ⊕ Pos) S :=
  Matrix.fromBlocks (Matrix.blockDiagonal' (fun j ↦ (g j).val)) 0 0
    (Matrix.blockDiagonal' (fun j ↦ ((g j)⁻¹).val.transpose))

private def splitLeviNonzeroHom :
    (∀ j, Matrix.GeneralLinearGroup (I j) S) →* Matrix.symplecticGroup Pos S where
  toFun g := ⟨splitLeviBlockMatrix I g, by
    have hg : Matrix.blockDiagonal' (fun j ↦ (g j).val) *
        (Matrix.blockDiagonal' (fun j ↦ ((g j)⁻¹).val.transpose)).transpose = 1 := by
      rw [Matrix.blockDiagonal'_transpose, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_one]
      congr 1
      funext j
      change (g j).val * (((g j)⁻¹).val.transpose).transpose = 1
      rw [Matrix.transpose_transpose, Units.mul_inv]
    have hgt := congrArg Matrix.transpose hg
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at hgt
    rw [SymplecticGroup.mem_iff, splitLeviBlockMatrix]
    simp only [Matrix.J, Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose,
      Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero,
      Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, neg_zero, hg, hgt]⟩
  map_one' := by
    apply Subtype.ext
    change splitLeviBlockMatrix I (1 : ∀ j, Matrix.GeneralLinearGroup (I j) S) = 1
    simp only [splitLeviBlockMatrix, Pi.one_apply, inv_one, Units.val_one, Matrix.transpose_one]
    change Matrix.fromBlocks (Matrix.blockDiagonal' (1 : ∀ j, Matrix (I j) (I j) S)) 0 0
      (Matrix.blockDiagonal' (1 : ∀ j, Matrix (I j) (I j) S)) = 1
    rw [Matrix.blockDiagonal'_one, Matrix.fromBlocks_one]
  map_mul' g h := by
    apply Subtype.ext
    change splitLeviBlockMatrix I (g * h) = splitLeviBlockMatrix I g * splitLeviBlockMatrix I h
    simp only [splitLeviBlockMatrix, Matrix.fromBlocks_multiply, Pi.mul_apply, _root_.mul_inv_rev,
      Units.val_mul, Matrix.transpose_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.blockDiagonal'_mul]

private theorem splitLeviBlockMatrix_commutes
    (d : J → ℝ) (A : Matrix.symplecticGroup Z S) (g : ∀ j, Matrix.GeneralLinearGroup (I j) S) :
    Commute (symplecticDirectSum (A, splitLeviNonzeroHom I g)).val
      (Matrix.diagonal (fun i ↦ algebraMap ℝ S (lemma47LeviSplitWeights I d i))) := by
  apply (commute_realDiagonal_iff_support _ _).mpr
  intro i j hij
  change (E).symm (Matrix.fromBlocks A.val 0 0 (splitLeviBlockMatrix I g)) i j = 0
  rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j)
  all_goals
    simp only [lemma47LeviSplitWeights, OrdinaryInduction.splitDiagonalWeights, Sum.elim_inl,
      Sum.elim_inr, Algebra.algebraMap_self_apply, neg_zero, neg_inj, ne_eq] at hij
  all_goals
    first | contradiction | rfl |
      exact Matrix.blockDiagonal'_apply_ne (fun j ↦ (g j).val) i.2 j.2
        (fun h ↦ hij (congrArg d h)) |
      exact Matrix.blockDiagonal'_apply_ne (fun j ↦ ((g j)⁻¹).val.transpose) i.2 j.2
        (fun h ↦ hij (congrArg d h))

private def splitLeviHom (d : J → ℝ) :
    (Matrix.symplecticGroup Z S × (∀ j, Matrix.GeneralLinearGroup (I j) S)) →*
      lemma47SplitLevi (Z := Z) (S := S) I d :=
  (symplecticDirectSum.comp
    ((MonoidHom.id (Matrix.symplecticGroup Z S)).prodMap (splitLeviNonzeroHom I))).codRestrict
      (lemma47SplitLevi (Z := Z) I d) (fun g ↦ splitLeviBlockMatrix_commutes I d g.1 g.2)

/-- The full Levi is the product of the residual symplectic group and
the general linear groups on the positive blocks. -/
def lemma47SplitLeviEquiv (d : J → ℝ) (hd : ∀ j, 0 < d j) (hinj : Function.Injective d) :
    (Matrix.symplecticGroup Z S × (∀ j, Matrix.GeneralLinearGroup (I j) S)) ≃*
      lemma47SplitLevi (Z := Z) (S := S) I d := by
  apply MulEquiv.ofBijective (splitLeviHom I d)
  constructor
  · intro a b hab
    have h := symplecticDirectSum_injective (congrArg Subtype.val hab)
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg (fun x ↦ x.2.val.toBlocks₁₁) h
    change Matrix.blockDiagonal' (fun j ↦ (a.2 j).val) =
      Matrix.blockDiagonal' (fun j ↦ (b.2 j).val) at h₂
    exact Prod.ext h₁ (funext fun j ↦ Units.ext (congrFun (Matrix.blockDiagonal'_inj.mp h₂) j))
  · intro g
    obtain ⟨A, B, hAB⟩ := lemma47_levi_split_decomposition I d hd hinj g.val.val
      g.val.property g.property
    refine ⟨(A, B), ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    apply (E).injective
    change E ((E).symm (Matrix.fromBlocks A.val 0 0 (splitLeviBlockMatrix I B))) = E g.val.val
    exact ((E).apply_symm_apply _).trans hAB.symm

/-- The product isomorphism uses the actual symplectic block matrices. -/
theorem lemma47SplitLeviEquiv_matrix (d : J → ℝ) (hd : ∀ j, 0 < d j)
    (hinj : Function.Injective d) (A : Matrix.symplecticGroup Z S)
    (B : ∀ j, Matrix.GeneralLinearGroup (I j) S) :
    E ((lemma47SplitLeviEquiv I d hd hinj (A, B)).val.val) =
      Matrix.fromBlocks A.val 0 0
        (Matrix.fromBlocks (Matrix.blockDiagonal' (fun j ↦ (B j).val)) 0 0
          (Matrix.blockDiagonal' (fun j ↦ ((B j)⁻¹).val.transpose))) :=
  (E).apply_symm_apply _

/-- In the split Levi product coordinates the maximal compact subgroup
restricts to the orthogonal subgroup of each general linear factor
and to the orthogonal symplectic subgroup of the residual factor. -/
theorem lemma47SplitLeviEquiv_orthogonal_iff (d : J → ℝ) (hd : ∀ j, 0 < d j)
    (hinj : Function.Injective d) (A : Matrix.symplecticGroup Z S)
    (B : ∀ j, Matrix.GeneralLinearGroup (I j) S) :
    (lemma47SplitLeviEquiv I d hd hinj (A, B)).val.val ∈ Matrix.orthogonalGroup Idx S ↔
      A.val ∈ Matrix.orthogonalGroup (Z ⊕ Z) S ∧
        ∀ j, (B j).val ∈ Matrix.orthogonalGroup (I j) S := by
  let X := (lemma47SplitLeviEquiv I d hd hinj (A, B)).val.val
  have ht : E X.transpose = (E X).transpose := rfl
  have hx : E X = Matrix.fromBlocks A.val 0 0 (splitLeviBlockMatrix I B) :=
    lemma47SplitLeviEquiv_matrix I d hd hinj A B
  change X ∈ Matrix.orthogonalGroup Idx S ↔ _
  rw [Matrix.mem_orthogonalGroup_iff', ← (E).injective.eq_iff, map_mul, map_one, ht, hx]
  simp only [splitLeviBlockMatrix, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.blockDiagonal'_transpose, Matrix.transpose_transpose, ← Matrix.blockDiagonal'_mul,
    Matrix.mem_orthogonalGroup_iff']
  rw [← (Matrix.fromBlocks_one : Matrix.fromBlocks (1 : Matrix (Z ⊕ Z) (Z ⊕ Z) S)
      0 0 (1 : Matrix (Pos ⊕ Pos) (Pos ⊕ Pos) S) = 1), Matrix.fromBlocks_inj]
  rw [← (Matrix.fromBlocks_one : Matrix.fromBlocks (1 : Matrix Pos Pos S)
      0 0 (1 : Matrix Pos Pos S) = 1), Matrix.fromBlocks_inj]
  simp only [← Matrix.blockDiagonal'_one, Matrix.blockDiagonal'_inj, true_and, and_true]
  constructor
  · rintro ⟨hA, hB, _⟩
    exact ⟨hA, congrFun hB⟩
  · rintro ⟨hA, hB⟩
    refine ⟨hA, funext hB, funext ?_⟩
    intro j
    have hb : (B j).val.transpose = ((B j)⁻¹).val := by
      rw [← Matrix.inv_eq_left_inv (hB j), Matrix.coe_units_inv]
    change ((B j)⁻¹).val * ((B j)⁻¹).val.transpose = 1
    rw [← hb, Matrix.transpose_transpose]
    exact hB j

end ClassicalFPP.SectionFour
