import ClassicalFPP.SectionFourLemma47CompactKernel
import ClassicalFPP.SectionFourLemma47LeviProduct
import ClassicalFPP.SymplecticReindex

/-! Product coordinates on the algebraic compact split stabilizer. -/

noncomputable section

open Matrix
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} {Z J T : Type} [Fintype Z] [DecidableEq Z] [Fintype J] [DecidableEq J]
  [CommRing T] [Algebra ℂ T]
  (I : J → Type) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  (e : Z ⊕ Sigma I ≃ Fin n) (d : J → ℝ)

/-- The split datum in the original coordinates. The residual block
has split value zero. -/
def lemma47SplitAxis : Fin n → ℝ :=
  (Sum.elim (fun _ : Z ↦ (0 : ℝ)) (fun i : Sigma I ↦ d i.1)).comp e.symm

local notation "w" => lemma47SplitAxis I e d
local notation "F" => symplecticCoordinateReindex (S := T) e
local notation "E" => SectionFive.quaternionicCompactBlockCoordinatesRing Z (Sigma I) T
local notation "L" => lemma47SplitLevi (Z := Z) (S := T) I d
local notation "D" => Matrix.diagonal (fun i ↦ algebraMap ℝ T
  (lemma47LeviSplitWeights (Z := Z) I d i))
local notation "Dn" => Matrix.diagonal (fun i ↦ algebraMap ℝ T
  (OrdinaryInduction.splitDiagonalWeights (R := ℝ) w i))

private theorem reindexSplitDiagonal : (F) D = Dn := by
  ext i j
  obtain ⟨a, rfl⟩ := (Equiv.sumCongr e e).surjective i
  obtain ⟨b, rfl⟩ := (Equiv.sumCongr e e).surjective j
  simp only [symplecticCoordinateReindex, Matrix.coe_reindexAlgEquiv,
    Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  change D a b = Dn ((Equiv.sumCongr e e) a) ((Equiv.sumCongr e e) b)
  by_cases h : a = b
  · subst b
    simp only [Matrix.diagonal_apply_eq]
    congr 1
    rcases a with x | x <;>
      simp [lemma47LeviSplitWeights, OrdinaryInduction.splitDiagonalWeights, lemma47SplitAxis]
  · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (fun he ↦ h
      ((Equiv.sumCongr e e).injective he))]

set_option linter.unusedSectionVars false in
private theorem originalSplitDiagonal :
    (symplecticComplexification ((1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement w)).val.map
      (algebraMap ℂ T) = Dn := by
  rw [lemma47ComplexSplitElement_matrix]
  ext i j
  by_cases h : i = j
  · subst j
    simp only [Matrix.map_apply, Matrix.diagonal_apply_eq]
    exact IsScalarTower.algebraMap_apply ℝ ℂ T _
  · rw [Matrix.map_apply, Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ h, map_zero]

local notation "CompactLevi" => {g : L //
  g.val.val ∈ Matrix.orthogonalGroup ((Z ⊕ Sigma I) ⊕ (Z ⊕ Sigma I)) T}

omit [Algebra ℂ T] in
private theorem reindexOrthogonal (X : Matrix ((Z ⊕ Sigma I) ⊕ (Z ⊕ Sigma I))
      ((Z ⊕ Sigma I) ⊕ (Z ⊕ Sigma I)) T) :
    ((F) X).transpose * (F) X = 1 ↔ X.transpose * X = 1 := by
  have h : (F) X.transpose = ((F) X).transpose := rfl
  rw [← h, ← map_mul]
  constructor
  · intro he
    exact (F).injective (he.trans (map_one (F)).symm)
  · intro he
    rw [he, map_one]

private theorem reindexCentralizes (X : Matrix ((Z ⊕ Sigma I) ⊕ (Z ⊕ Sigma I))
      ((Z ⊕ Sigma I) ⊕ (Z ⊕ Sigma I)) T) :
    Commute ((F) X) ((symplecticComplexification
      ((1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement w)).val.map (algebraMap ℂ T)) ↔
      Commute X D := by
  rw [originalSplitDiagonal I e d, ← reindexSplitDiagonal I e d]
  change (F) X * (F) D = (F) D * (F) X ↔ X * D = D * X
  rw [← map_mul, ← map_mul, (F).injective.eq_iff]

private def reindexCompactLevi :
    CompactLevi ≃ lemma47SplitCompactMatrixPoints w T where
  toFun x := ⟨(F) x.val.val.val,
    (symplecticCoordinateReindex_mem_iff e x.val.val.val).mpr x.val.val.property,
    (reindexOrthogonal I e x.val.val.val).mpr
      ((Matrix.mem_orthogonalGroup_iff' _ _).mp x.property),
    (reindexCentralizes I e d x.val.val.val).mpr x.val.property⟩
  invFun x := by
    let Y := (F).symm x.val
    have hY : (F) Y = x.val := (F).apply_symm_apply _
    have hp : (F) Y ∈ Matrix.symplecticGroup (Fin n) T := hY.symm ▸ x.property.1
    have ho : ((F) Y).transpose * (F) Y = 1 := hY.symm ▸ x.property.2.1
    have hc : Commute ((F) Y) ((symplecticComplexification
        ((1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement w)).val.map (algebraMap ℂ T)) :=
      hY.symm ▸ x.property.2.2
    exact ⟨⟨⟨Y, (symplecticCoordinateReindex_mem_iff e Y).mp hp⟩,
      (reindexCentralizes I e d Y).mp hc⟩, (Matrix.mem_orthogonalGroup_iff' _ _).mpr
      ((reindexOrthogonal I e Y).mp ho)⟩
  left_inv x := Subtype.ext (Subtype.ext (Subtype.ext ((F).symm_apply_apply _)))
  right_inv x := Subtype.ext ((F).apply_symm_apply _)

/-- The product of the residual orthogonal symplectic group and the
orthogonal groups of the nonzero split factors. -/
abbrev lemma47CompactBlockProduct (T : Type) [CommRing T] :=
  {x : Matrix.symplecticGroup Z T × (∀ j, Matrix.GeneralLinearGroup (I j) T) //
    x.1.val ∈ Matrix.orthogonalGroup (Z ⊕ Z) T ∧
      ∀ j, (x.2 j).val ∈ Matrix.orthogonalGroup (I j) T}

/-- The complex algebraic points of the full compact inducing subgroup
are the product of the residual compact factor and the orthogonal
split factors over every complex algebra. -/
def lemma47SplitCompactBlockPointsEquiv (hd : ∀ j, 0 < d j) (he : Function.Injective d) :
    (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w →ₐ[ℂ] T) ≃
      lemma47CompactBlockProduct (Z := Z) I T := by
  let f : lemma47CompactBlockProduct (Z := Z) I T ≃ CompactLevi :=
    Equiv.subtypeEquiv (lemma47SplitLeviEquiv I d hd he).toEquiv
      (fun x ↦ (lemma47SplitLeviEquiv_orthogonal_iff I d hd he x.1 x.2).symm)
  exact (lemma47SplitCompactPointsEquiv w).trans ((reindexCompactLevi I e d).symm.trans f.symm)

/-- A point of one nonzero orthogonal factor, regarded as a point of
the original compact split stabilizer. Its residual factor and every
other orthogonal factor are the identity. -/
def lemma47SplitCompactBlockPoint_single
    (hd : ∀ j, 0 < d j) (he : Function.Injective d) (j : J)
    (u : Matrix.GeneralLinearGroup (I j) T) (hu : u.val ∈ Matrix.orthogonalGroup (I j) T) :
    ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w →ₐ[ℂ] T := by
  refine (lemma47SplitCompactBlockPointsEquiv I e d hd he).symm
    ⟨(1, Function.update (fun j ↦ (1 : Matrix.GeneralLinearGroup (I j) T)) j u), ?_, ?_⟩
  · exact (Matrix.mem_orthogonalGroup_iff' _ _).mpr (by simp)
  · intro k
    by_cases hk : k = j
    · subst k
      simpa only [Function.update_self] using hu
    · change (Function.update (fun i ↦ (1 : Matrix.GeneralLinearGroup (I i) T)) j u k).val ∈
        Matrix.orthogonalGroup (I k) T
      rw [Function.update_of_ne hk]
      exact (Matrix.mem_orthogonalGroup_iff' _ _).mpr (by simp)

/-- Recovering the orthogonal blocks of a point supported on one
factor returns the given orthogonal matrix in that factor. -/
theorem lemma47SplitCompactBlockPoint_single_factors
    (hd : ∀ j, 0 < d j) (he : Function.Injective d) (j : J)
    (u : Matrix.GeneralLinearGroup (I j) T) (hu : u.val ∈ Matrix.orthogonalGroup (I j) T) :
    (lemma47SplitCompactBlockPointsEquiv I e d hd he
      (lemma47SplitCompactBlockPoint_single I e d hd he j u hu)).val =
      (1, Function.update (fun k ↦ (1 : Matrix.GeneralLinearGroup (I k) T)) j u) := by
  unfold lemma47SplitCompactBlockPoint_single
  rw [Equiv.apply_symm_apply]


/-- The inverse product parametrization has the specified block
diagonal matrix in the original symplectic coordinates. -/
theorem lemma47SplitCompactBlockPointsEquiv_symm_matrix
    (hd : ∀ j, 0 < d j) (he : Function.Injective d) (a : lemma47CompactBlockProduct (Z := Z) I T) :
    (lemma47SplitCompactPointsEquiv w
      ((lemma47SplitCompactBlockPointsEquiv I e d hd he).symm a)).val =
    (F) ((lemma47SplitLeviEquiv I d hd he a.val).val.val) := by
  let f : lemma47CompactBlockProduct (Z := Z) I T ≃ CompactLevi :=
    Equiv.subtypeEquiv (lemma47SplitLeviEquiv I d hd he).toEquiv
      (fun a ↦ (lemma47SplitLeviEquiv_orthogonal_iff I d hd he a.1 a.2).symm)
  have h := congrArg Subtype.val ((lemma47SplitCompactPointsEquiv w).apply_symm_apply
    (reindexCompactLevi I e d (f a)))
  exact h


/-- The compact defining matrix in split product coordinates consists
of the residual matrix and the two copies of the orthogonal blocks. -/
theorem lemma47SplitCompactBlockPointsEquiv_blockMatrix
    (hd : ∀ j, 0 < d j) (he : Function.Injective d)
    (p : ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w →ₐ[ℂ] T) :
    let a := lemma47SplitCompactBlockPointsEquiv I e d hd he p
    (E) ((F).symm ((lemma47SplitCompactPointsEquiv w p).val)) =
      Matrix.fromBlocks a.val.1.val 0 0
        (Matrix.fromBlocks (Matrix.blockDiagonal' (fun j ↦ (a.val.2 j).val)) 0 0
          (Matrix.blockDiagonal' (fun j ↦ ((a.val.2 j)⁻¹).val.transpose))) := by
  let a := lemma47SplitCompactBlockPointsEquiv I e d hd he p
  have h := lemma47SplitCompactBlockPointsEquiv_symm_matrix I e d hd he a
  change (lemma47SplitCompactPointsEquiv w
    ((lemma47SplitCompactBlockPointsEquiv I e d hd he).symm
      (lemma47SplitCompactBlockPointsEquiv I e d hd he p))).val =
    (F) ((lemma47SplitLeviEquiv I d hd he a.val).val.val) at h
  rw [Equiv.symm_apply_apply] at h
  change (E) ((F).symm ((lemma47SplitCompactPointsEquiv w p).val)) = _
  rw [h, (F).symm_apply_apply]
  exact lemma47SplitLeviEquiv_matrix I d hd he a.val.1 a.val.2

/-- The residual compact factor is recovered by taking the
corresponding block of the defining matrix. -/
theorem lemma47SplitCompactBlockPointsEquiv_residual_matrix
    (hd : ∀ j, 0 < d j) (he : Function.Injective d)
    (p : ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w →ₐ[ℂ] T) :
    (lemma47SplitCompactBlockPointsEquiv I e d hd he p).val.1.val =
      ((E) ((F).symm ((lemma47SplitCompactPointsEquiv w p).val))).toBlocks₁₁ := by
  rw [lemma47SplitCompactBlockPointsEquiv_blockMatrix I e d hd he p,
    Matrix.toBlocks_fromBlocks₁₁]

/-- Each orthogonal factor is recovered by taking its positive
split block of the defining matrix. -/
theorem lemma47SplitCompactBlockPointsEquiv_positive_matrix
    (hd : ∀ j, 0 < d j) (he : Function.Injective d)
    (p : ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w →ₐ[ℂ] T) (j : J) :
    ((lemma47SplitCompactBlockPointsEquiv I e d hd he p).val.2 j).val =
      Matrix.blockDiag' (((E) ((F).symm ((lemma47SplitCompactPointsEquiv w p).val))).toBlocks₂₂
        |>.toBlocks₁₁) j := by
  rw [lemma47SplitCompactBlockPointsEquiv_blockMatrix I e d hd he p, Matrix.toBlocks_fromBlocks₂₂,
    Matrix.toBlocks_fromBlocks₁₁, Matrix.blockDiag'_blockDiagonal']


section ScalarChange

variable {S : Type} [CommRing S] [Algebra ℂ S]
  (a : S →ₐ[ℂ] T)

private theorem compactPoints_scalarChange
    (p : ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w →ₐ[ℂ] S) :
    (lemma47SplitCompactPointsEquiv w (a.comp p)).val =
      ((lemma47SplitCompactPointsEquiv w p).val).map a := by
  rw [lemma47SplitCompactPointsEquiv_matrix, lemma47SplitCompactPointsEquiv_matrix, Matrix.map_map]
  rfl

/-- The residual block of a compact point commutes with change of
coefficient algebra. -/
theorem lemma47SplitCompactBlockPointsEquiv_residual_map
    (hd : ∀ j, 0 < d j) (he : Function.Injective d)
    (p : ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w →ₐ[ℂ] S) :
    (lemma47SplitCompactBlockPointsEquiv I e d hd he (a.comp p)).val.1.val =
      ((lemma47SplitCompactBlockPointsEquiv I e d hd he p).val.1.val).map a := by
  rw [lemma47SplitCompactBlockPointsEquiv_residual_matrix,
    lemma47SplitCompactBlockPointsEquiv_residual_matrix, compactPoints_scalarChange I e d a p]
  rfl

/-- The positive split blocks of a compact point commute with change
of coefficient algebra. -/
theorem lemma47SplitCompactBlockPointsEquiv_positive_map
    (hd : ∀ j, 0 < d j) (he : Function.Injective d)
    (p : ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w →ₐ[ℂ] S) (j : J) :
    ((lemma47SplitCompactBlockPointsEquiv I e d hd he (a.comp p)).val.2 j).val =
      (((lemma47SplitCompactBlockPointsEquiv I e d hd he p).val.2 j).val).map a := by
  rw [lemma47SplitCompactBlockPointsEquiv_positive_matrix,
    lemma47SplitCompactBlockPointsEquiv_positive_matrix, compactPoints_scalarChange I e d a p]
  rfl

end ScalarChange

end ClassicalFPP.SectionFour
