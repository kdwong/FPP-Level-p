import ClassicalFPP.SectionSixBlockGroupTopology
import ClassicalFPP.SectionSixSignatureCentralizer

/-! The topological centralizer decomposition in the original signature coordinates. -/

noncomputable section
open Matrix Topology
open scoped Classical
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable {J K : Type*} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

theorem orthogonalCentralizerGroupReindex_symm_matrix (e : J ≃ K) (D T : Matrix J J ℝ)
    (g : orthogonalMatrixCentralizerGroup (Matrix.reindexAlgEquiv ℝ ℝ e D)
      (Matrix.reindexAlgEquiv ℝ ℝ e T)) :
    (((orthogonalCentralizerGroupReindexEquiv e D T).symm g).val : Matrix J J ℝ) =
      (g.val : Matrix K K ℝ).submatrix e e := by
  have h : ((((orthogonalCentralizerGroupReindexEquiv e D T).symm g).val : Matrix J J ℝ).submatrix
      e.symm e.symm) = (g.val : Matrix K K ℝ) :=
    congrArg (fun x : orthogonalMatrixCentralizerGroup (Matrix.reindexAlgEquiv ℝ ℝ e D)
      (Matrix.reindexAlgEquiv ℝ ℝ e T) ↦ (x.val : Matrix K K ℝ))
      ((orthogonalCentralizerGroupReindexEquiv e D T).apply_symm_apply g)
  ext i j
  have hij := congrArg (fun M : Matrix K K ℝ ↦ M (e i) (e j)) h
  simpa only [Matrix.submatrix_apply, e.symm_apply_apply] using hij

def orthogonalCentralizerGroupReindexTopologicalEquiv (e : J ≃ K) (D T : Matrix J J ℝ) :
    orthogonalMatrixCentralizerGroup D T ≃ₜ*
      orthogonalMatrixCentralizerGroup (Matrix.reindexAlgEquiv ℝ ℝ e D)
        (Matrix.reindexAlgEquiv ℝ ℝ e T) where
  __ := orthogonalCentralizerGroupReindexEquiv e D T
  continuous_toFun := by
    apply continuous_matrix_subgroup_map _ _ (orthogonalCentralizerGroupReindexEquiv e D T).map_inv
    change Continuous (fun g : orthogonalMatrixCentralizerGroup D T ↦
      (g.val : Matrix J J ℝ).submatrix e.symm e.symm)
    exact (continuous_matrix_submatrix e.symm).comp (matrix_subgroup_val_continuous _)
  continuous_invFun := by
    apply continuous_matrix_subgroup_map _ _ (orthogonalCentralizerGroupReindexEquiv e D T).symm.map_inv
    simp_rw [orthogonalCentralizerGroupReindex_symm_matrix]
    exact (continuous_matrix_submatrix e).comp (matrix_subgroup_val_continuous _)

def reindexedCentralizerTopologicalEquivTo (e : J ≃ K) (D T : Matrix J J ℝ)
    (D' T' : Matrix K K ℝ) (hD : Matrix.reindexAlgEquiv ℝ ℝ e D = D')
    (hT : Matrix.reindexAlgEquiv ℝ ℝ e T = T') :
    orthogonalMatrixCentralizerGroup D T ≃ₜ* orthogonalMatrixCentralizerGroup D' T' := by
  have r := orthogonalCentralizerGroupReindexTopologicalEquiv e D T
  rw [hD, hT] at r
  exact r

def reindexedCentralizerGroupEquivTo (e : J ≃ K) (D T : Matrix J J ℝ)
    (D' T' : Matrix K K ℝ) (hD : Matrix.reindexAlgEquiv ℝ ℝ e D = D')
    (hT : Matrix.reindexAlgEquiv ℝ ℝ e T = T') :
    orthogonalMatrixCentralizerGroup D T ≃* orthogonalMatrixCentralizerGroup D' T' := by
  have r := orthogonalCentralizerGroupReindexEquiv e D T
  rw [hD, hT] at r
  exact r

theorem reindexedCentralizerTopologicalEquivTo_toMulEquiv (e : J ≃ K) (D T : Matrix J J ℝ)
    (D' T' : Matrix K K ℝ) (hD : Matrix.reindexAlgEquiv ℝ ℝ e D = D')
    (hT : Matrix.reindexAlgEquiv ℝ ℝ e T = T') :
    (reindexedCentralizerTopologicalEquivTo e D T D' T' hD hT).toMulEquiv =
      reindexedCentralizerGroupEquivTo e D T D' T' hD hT := by
  subst D'
  subst T'
  rfl

variable (E I F L : Type*) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype L] [DecidableEq L]

def signatureCentralizerGroupTopologicalEquiv (a : I → ℝ) (b : L → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ k, 0 ≤ b k) :
    (starFormPreservingUnits
        (rotationZeroForm (Sum.elim a b) (signatureZeroAxisForm E F) (signaturePlaneSign I L)) ×
      ∀ v : RotationPositiveLevel (Sum.elim a b),
        unitarySignatureGroup (rotationLevelForm (Sum.elim a b) (signaturePlaneSign I L) v)) ≃ₜ*
      orthogonalMatrixCentralizerGroup (realOrthogonalSignatureMatrix E I F L)
        (signatureRotationMatrix E I F L a b) := by
  letI : DecidableEq (RotationNormalIndex (E ⊕ F) (Sum.elim a b)) := instDecidableEqSum
  let e := signatureLevelIndexEquiv E I F L a b ha hb
  have hd : Matrix.reindexAlgEquiv ℝ ℝ e.symm (realOrthogonalSignatureMatrix E I F L) =
      fullRotationForm
        (rotationZeroForm (Sum.elim a b) (signatureZeroAxisForm E F) (signaturePlaneSign I L))
        (rotationLevelForm (Sum.elim a b) (signaturePlaneSign I L)) := by
    change (realOrthogonalSignatureMatrix E I F L).submatrix e e = _
    exact signature_form_level_coordinates E I F L a b ha hb
  have ht : Matrix.reindexAlgEquiv ℝ ℝ e.symm (signatureRotationMatrix E I F L a b) =
      fullRotationOperator (Z := RotationZeroSpaceIndex (E ⊕ F) (Sum.elim a b))
        (I := RotationLevelIndex (Sum.elim a b))
        (fun v : RotationPositiveLevel (Sum.elim a b) ↦ v.val) := by
    change (signatureRotationMatrix E I F L a b).submatrix e e = _
    exact signature_rotation_level_coordinates E I F L a b ha hb
  let r := reindexedCentralizerTopologicalEquivTo e.symm
    (realOrthogonalSignatureMatrix E I F L) (signatureRotationMatrix E I F L a b) _ _ hd ht
  exact (orthogonalAllBlocksGroupTopologicalEquiv _ _ (fun v : RotationPositiveLevel (Sum.elim a b) ↦ v.val)
    Subtype.val_injective (rotationPositiveLevel_pos (Sum.elim a b))).trans r.symm

theorem signatureCentralizerGroupTopologicalEquiv_toMulEquiv (a : I → ℝ) (b : L → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ k, 0 ≤ b k) :
    (signatureCentralizerGroupTopologicalEquiv E I F L a b ha hb).toMulEquiv =
      signatureCentralizerGroupEquiv E I F L a b ha hb := by
  letI : DecidableEq (RotationNormalIndex (E ⊕ F) (Sum.elim a b)) := instDecidableEqSum
  dsimp only [signatureCentralizerGroupTopologicalEquiv,
    ContinuousMulEquiv.trans, ContinuousMulEquiv.symm]
  rw [reindexedCentralizerTopologicalEquivTo_toMulEquiv]
  rfl

theorem signatureCentralizer_identity_component_iff (a : I → ℝ) (b : L → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ k, 0 ≤ b k)
    (g : starFormPreservingUnits
        (rotationZeroForm (Sum.elim a b) (signatureZeroAxisForm E F) (signaturePlaneSign I L)) ×
      ∀ v : RotationPositiveLevel (Sum.elim a b),
        unitarySignatureGroup (rotationLevelForm (Sum.elim a b) (signaturePlaneSign I L) v)) :
    signatureCentralizerGroupEquiv E I F L a b ha hb g ∈ connectedComponent 1 ↔
      g.1 ∈ connectedComponent 1 ∧ ∀ v, g.2 v ∈ connectedComponent 1 := by
  letI : DecidableEq (RotationNormalIndex (E ⊕ F) (Sum.elim a b)) := instDecidableEqSum
  rw [← signatureCentralizerGroupTopologicalEquiv_toMulEquiv]
  change (signatureCentralizerGroupTopologicalEquiv E I F L a b ha hb) g ∈ connectedComponent 1 ↔ _
  refine (topologicalGroupEquiv_mem_identity_component_iff
    (signatureCentralizerGroupTopologicalEquiv E I F L a b ha hb) g).trans ?_
  rw [show (1 : starFormPreservingUnits
      (rotationZeroForm (Sum.elim a b) (signatureZeroAxisForm E F) (signaturePlaneSign I L)) ×
        ∀ v : RotationPositiveLevel (Sum.elim a b),
          unitarySignatureGroup (rotationLevelForm (Sum.elim a b) (signaturePlaneSign I L) v)) = (1, 1) from rfl,
    connectedComponent_prod, connectedComponent_pi]
  simp only [Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies, Pi.one_apply]

end ClassicalFPP.SectionSix
