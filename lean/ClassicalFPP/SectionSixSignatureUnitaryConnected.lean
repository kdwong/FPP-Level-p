import ClassicalFPP.SectionSixIndefiniteUnitaryPaths
import ClassicalFPP.SectionSixSignatureGroupTopology

/-! The positive unitary factors in the original connected orthogonal group. -/

noncomputable section
open Matrix Topology
open scoped Classical ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem pathConnectedSpace_real_sign_unitary (d : J → ℝ)
    (hd : ∀ j, d j = 1 ∨ d j = -1) :
    PathConnectedSpace (unitarySignatureGroup (Matrix.diagonal d)) := by
  change PathConnectedSpace (starFormPreservingUnits
    ((Matrix.diagonal d).map (algebraMap ℝ ℂ)))
  apply pathConnectedSpace_indefinite_unitary
  · ext i j
    by_cases hij : i = j
    · subst j
      rcases hd i with h | h <;>
        simp [Matrix.star_apply, Matrix.map_apply, Matrix.diagonal_apply, h]
    · simp [Matrix.star_apply, Matrix.map_apply, Matrix.diagonal_apply, hij, Ne.symm hij]
  · rw [Matrix.diagonal_map (map_zero (algebraMap ℝ ℂ)),
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    rcases hd i with h | h <;> simp [h]

variable (E I F K : Type*) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]

theorem pathConnectedSpace_signature_unitary_level (a : I → ℝ) (b : K → ℝ)
    (v : RotationPositiveLevel (Sum.elim a b)) :
    PathConnectedSpace (unitarySignatureGroup
      (rotationLevelForm (Sum.elim a b) (signaturePlaneSign I K) v)) := by
  apply pathConnectedSpace_real_sign_unitary
  intro q
  rcases q.val with i | k
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem signatureCentralizer_identity_component_iff_zero (a : I → ℝ) (b : K → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ k, 0 ≤ b k)
    (g : starFormPreservingUnits
        (rotationZeroForm (Sum.elim a b) (signatureZeroAxisForm E F) (signaturePlaneSign I K)) ×
      ∀ v : RotationPositiveLevel (Sum.elim a b),
        unitarySignatureGroup (rotationLevelForm (Sum.elim a b) (signaturePlaneSign I K) v)) :
    signatureCentralizerGroupEquiv E I F K a b ha hb g ∈ connectedComponent 1 ↔
      g.1 ∈ connectedComponent 1 := by
  letI : DecidableEq (RotationNormalIndex (E ⊕ F) (Sum.elim a b)) := instDecidableEqSum
  rw [signatureCentralizer_identity_component_iff]
  constructor
  · exact And.left
  · intro hzero
    refine ⟨hzero, fun v ↦ ?_⟩
    letI := pathConnectedSpace_signature_unitary_level I K a b v
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.mem_univ _

theorem signatureUnitary_image_mem_connected_orthogonal (a : I → ℝ) (b : K → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ k, 0 ≤ b k)
    (g : ∀ v : RotationPositiveLevel (Sum.elim a b),
      unitarySignatureGroup (rotationLevelForm (Sum.elim a b) (signaturePlaneSign I K) v)) :
    (⟨(signatureCentralizerGroupEquiv E I F K a b ha hb (1, g)).val,
      (signatureCentralizerGroupEquiv E I F K a b ha hb (1, g)).property.1⟩ :
        starFormPreservingUnits (realOrthogonalSignatureMatrix E I F K)) ∈
      connectedComponent 1 := by
  letI : DecidableEq (RotationNormalIndex (E ⊕ F) (Sum.elim a b)) := instDecidableEqSum
  have hC : signatureCentralizerGroupEquiv E I F K a b ha hb (1, g) ∈ connectedComponent 1 :=
    (signatureCentralizer_identity_component_iff_zero E I F K a b ha hb (1, g)).mpr
      mem_connectedComponent
  have hincl : Continuous (fun c : orthogonalMatrixCentralizerGroup
      (realOrthogonalSignatureMatrix E I F K) (signatureRotationMatrix E I F K a b) ↦
      (⟨c.val, c.property.1⟩ : starFormPreservingUnits (realOrthogonalSignatureMatrix E I F K))) := by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    exact continuous_subtype_val
  exact hincl.mapsTo_connectedComponent 1 hC

end ClassicalFPP.SectionSix
