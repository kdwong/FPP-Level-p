import ClassicalFPP.SectionFourCentralOrdinaryCartanPairCompatibility
import ClassicalFPP.MixedCartanJointCentralizerBaseChange

/-! The full common compact stabilizer acts trivially on the common Cartan. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) (μ : Fin n → ℤ)
  {j b : ℕ} (hlen : 2 * s + j + b = n)
  (hform : ∀ i, μ i =
    if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "I" => Fin n ⊕ Fin n
local notation "E" => MixedCartanCoordinates.element
  (centralPairedMatrix s hs) (centralPairedMatrix_transpose s hs)
  (centralPairedMatrix_square s hs)

/-- The paper's mixed Cartan coordinates are literal conjugation by
the chosen complex symplectic matrix. -/
theorem centralCommonCoordinates_matrix (X : g) :
    (centralCommonCoordinates s hs X).val =
      ((E)⁻¹).val * (symplecticComplexification X).val * (E).val := by
  change (MixedCartanCoordinates.lieCoordinates
    (centralPairedMatrix s hs) (centralPairedMatrix_transpose s hs)
    (centralPairedMatrix_square s hs) (symplecticComplexification X)).val = _
  exact MixedCartanCoordinates.lieCoordinates_matrix _ _ _ _

private def jointSplitWeights : I → ℂ :=
  Sum.elim (fun i ↦ ((centralRegularSplitCoefficient s hs i : ℝ) : ℂ))
    (fun i ↦ -((centralRegularSplitCoefficient s hs i : ℝ) : ℂ))

private def jointContentWeights : I → ℂ :=
  Sum.elim (fun i ↦ ((signedContent μ i : ℝ) : ℂ))
    (fun i ↦ -((signedContent μ i : ℝ) : ℂ))

private theorem regularSplit_coordinates :
    (centralCommonCoordinates s hs (centralRegularComplexSplit s hs)).val =
      Matrix.diagonal (jointSplitWeights s hs) := by
  rw [centralRegularComplexSplit, centralRegularRealSplit,
    centralCommonCoordinates_realSplit]
  simp only [Matrix.diagonal_neg, Matrix.fromBlocks_diagonal]
  rfl

include hlen hform in
private theorem contentGrading_coordinates :
    (centralCommonCoordinates s hs
      (originalNativeParameterElement n (signedContent μ))).val =
      Matrix.diagonal (jointContentWeights μ) := by
  rw [centralCommonCoordinates_parameter s hs _
    (central_normal_content_paired_neg s hs μ hlen hform)]
  simp only [Matrix.diagonal_neg, Matrix.fromBlocks_diagonal]
  rfl

local notation "T" => centralOriginalCommonCompactCoordinateAlgebra s hs μ
local notation "B" => ℂ ⊗[ℝ] T

/-- The mixed coordinates commute with extension from complex scalars
to the actual common compact coordinate algebra. -/
theorem centralCommonCoordinates_matrix_baseChange (X : g) :
    (centralCommonCoordinates s hs X).val.map (algebraMap ℂ B) =
      ((E)⁻¹).val.map (algebraMap ℂ B) *
        (symplecticComplexification X).val.map (algebraMap ℂ B) *
          (E).val.map (algebraMap ℂ B) := by
  have h := congrArg (fun M : Matrix I I ℂ ↦ M.map (algebraMap ℂ B))
    (centralCommonCoordinates_matrix s hs X)
  simpa only [Matrix.map_mul] using h

/-- The chosen change-of-basis matrix remains invertible over the
common compact coordinate algebra. -/
theorem centralCommonCoordinates_change_inverse :
    (E).val.map (algebraMap ℂ B) *
      ((E)⁻¹).val.map (algebraMap ℂ B) = 1 := by
  rw [← Matrix.map_mul]
  have h := congrArg Subtype.val (mul_inv_cancel (E))
  change (E).val * ((E)⁻¹).val = (1 : Matrix I I ℂ) at h
  rw [h]
  exact Matrix.map_one (algebraMap ℂ B) (map_zero _) (map_one _)

private theorem regularSplit_matrix_baseChange :
    ((E)⁻¹).val.map (algebraMap ℂ B) *
        (symplecticComplexification (centralRegularComplexSplit s hs)).val.map
          (algebraMap ℂ B) * (E).val.map (algebraMap ℂ B) =
      Matrix.diagonal (fun i ↦ algebraMap ℂ B (jointSplitWeights s hs i)) := by
  rw [← centralCommonCoordinates_matrix_baseChange,
    regularSplit_coordinates]
  exact Matrix.diagonal_map (map_zero _)

include hlen hform in
private theorem contentGrading_matrix_baseChange :
    ((E)⁻¹).val.map (algebraMap ℂ B) *
        (symplecticComplexification
          (originalNativeParameterElement n (signedContent μ))).val.map
          (algebraMap ℂ B) * (E).val.map (algebraMap ℂ B) =
      Matrix.diagonal (fun i ↦ algebraMap ℂ B (jointContentWeights μ i)) := by
  rw [← centralCommonCoordinates_matrix_baseChange,
    contentGrading_coordinates s hs μ hlen hform]
  exact Matrix.diagonal_map (map_zero _)

/- Every element of the full common compact stabilizer fixes each
element of the common Cartan under the actual rational adjoint coaction. -/
include hlen hform in
theorem centralOriginalCommonAdjoint_fixes_cartan
    (H : centralCommonCartan s hs) :
    (centralOriginalCommonAmbientPair s hs μ).adjoint.coact H.val =
      H.val ⊗ₜ[ℂ] (1 : B) := by
  let p : (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) →ₐ[ℂ] B :=
    (centralOriginalCommonComplexRestriction s hs μ).toAlgHom
  let Y : g := centralRegularComplexSplit s hs
  let Z : g := originalNativeParameterElement n (signedContent μ)
  have hYfix : TensorProduct.map LinearMap.id p.toLinearMap
      ((compactOriginalAdjoint n).coact Y) = Y ⊗ₜ[ℂ] (1 : B) := by
    change (centralOriginalCommonAmbientPair s hs μ).adjoint.coact Y = _
    exact centralOriginalCommonAdjoint_fixes_split s hs μ
  have hZfix : TensorProduct.map LinearMap.id p.toLinearMap
      ((compactOriginalAdjoint n).coact Z) = Z ⊗ₜ[ℂ] (1 : B) := by
    change (centralOriginalCommonAmbientPair s hs μ).adjoint.coact Z = _
    exact centralOriginalCommonAdjoint_fixes_grading s hs μ
  have hYcomm := (originalAdjoint_specialize_fixed_iff n p Y).mp hYfix
  have hZcomm := (originalAdjoint_specialize_fixed_iff n p Z).mp hZfix
  have hsep : MixedCartanJointCentralizer.Separates
      (jointSplitWeights s hs) (jointContentWeights μ) :=
    central_signed_joint_separates s hs μ hlen hform
  have hHdiag :
      (((E)⁻¹).val.map (algebraMap ℂ B) *
        (symplecticComplexification H.val).val.map (algebraMap ℂ B) *
          (E).val.map (algebraMap ℂ B)).IsDiag := by
    rw [← centralCommonCoordinates_matrix_baseChange s hs μ H.val]
    have hd := H.property
    change (centralCommonCoordinates s hs H.val).val.IsDiag at hd
    exact hd.map (map_zero _)
  have hcomm := MixedCartanJointCentralizer.joint_commute_of_conjugate_diagonal
    (jointSplitWeights s hs) (jointContentWeights μ) hsep
    ((E).val.map (algebraMap ℂ B)) (((E)⁻¹).val.map (algebraMap ℂ B))
    ((compactComplexDefiningMatrix n).map p)
    ((symplecticComplexification Y).val.map (algebraMap ℂ B))
    ((symplecticComplexification Z).val.map (algebraMap ℂ B))
    ((symplecticComplexification H.val).val.map (algebraMap ℂ B))
    (centralCommonCoordinates_change_inverse s hs μ)
    (regularSplit_matrix_baseChange s hs μ)
    (contentGrading_matrix_baseChange s hs μ hlen hform)
    hHdiag hYcomm.eq hZcomm.eq
  change TensorProduct.map LinearMap.id p.toLinearMap
    ((compactOriginalAdjoint n).coact H.val) = H.val ⊗ₜ[ℂ] (1 : B)
  exact (originalAdjoint_specialize_fixed_iff n p H.val).mpr
    ((commute_iff_eq _ _).mpr hcomm)

/- The full common compact stabilizer acts trivially on the actual
common Cartan pair, including its disconnected components. -/
include hlen hform in
theorem centralOriginalCommonCartanPair_adjoint_trivial
    (H : centralCommonCartan s hs) :
    (centralOriginalCommonCartanPair s hs μ hlen hform).adjoint.coact H =
      H ⊗ₜ[ℂ] (1 : B) := by
  let C := centralOriginalCommonCartanPair s hs μ hlen hform
  let P := centralOriginalCommonAmbientPair s hs μ
  have hinj : Function.Injective
      ((centralCommonCartan s hs).incl.toLinearMap.rTensor B) :=
    Module.Flat.rTensor_preserves_injective_linearMap
      (centralCommonCartan s hs).incl.toLinearMap Subtype.val_injective
  apply hinj
  have hc := LinearMap.congr_fun
    (centralOriginalCommonCartanPair_adjoint s hs μ hlen hform) H
  change ((centralCommonCartan s hs).incl.toLinearMap.rTensor B)
      (C.adjoint.coact H) = P.adjoint.coact H.val at hc
  calc
    ((centralCommonCartan s hs).incl.toLinearMap.rTensor B)
        (C.adjoint.coact H) = H.val ⊗ₜ[ℂ] (1 : B) :=
      hc.trans (centralOriginalCommonAdjoint_fixes_cartan s hs μ hlen hform H)
    _ = ((centralCommonCartan s hs).incl.toLinearMap.rTensor B)
        (H ⊗ₜ[ℂ] (1 : B)) := by
      change H.val ⊗ₜ[ℂ] (1 : B) = H.val ⊗ₜ[ℂ] (1 : B)
      rfl

end ClassicalFPP.SectionFour
