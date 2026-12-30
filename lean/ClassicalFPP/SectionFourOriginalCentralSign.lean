import ClassicalFPP.SectionFourOriginalBottomInput
import ClassicalFPP.SectionFourOriginalTwistWeights
import ClassicalFPP.SectionFourCentralEigenvalue

noncomputable section
open Matrix LieAlgebra WithConv Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped Classical TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private theorem commute_diagonal_function {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (c : I → ℝ) (f : ℝ → ℝ)
    (h : Commute (Matrix.diagonal (fun i ↦ (c i : ℂ))) A) :
    Commute (Matrix.diagonal (fun i ↦ (f (c i) : ℂ))) A := by
  apply (commute_iff_eq _ _).mpr
  ext i j
  have he := congrArg (fun M : Matrix I I ℂ ↦ M i j) h.eq
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at he ⊢
  by_cases hz : A i j = 0
  · simp [hz]
  · have hc : c i = c j := Complex.ofReal_injective
      (mul_right_cancel₀ hz (he.trans (mul_comm _ _)))
    rw [hc, mul_comm]

private theorem gradingSign_neg (x : ℝ) : gradingSign (-x) = -gradingSign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [gradingSign_of_neg hx, gradingSign_of_pos (neg_pos.mpr hx)]
    norm_num
  · simp [gradingSign]
  · rw [gradingSign_of_pos hx, gradingSign_of_neg (neg_neg_of_pos hx)]

def originalGradingSignVector {n : ℕ} (c : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ (gradingSign (c i) : ℝ)

private theorem signedSign (n : ℕ) (c : Fin n → ℝ) (p : Fin n ⊕ Fin n) :
    signedRealDiagonal (originalGradingSignVector c) p =
      (gradingSign (signedRealDiagonal c p) : ℝ) := by
  cases p <;> simp [signedRealDiagonal, originalGradingSignVector, gradingSign_neg]

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "C" => originalNativeSymplecticMatrixCoordinates n

private theorem native_parameter_diagonal (c : Fin n → ℝ) :
    ((C).lie (originalNativeParameterElement n c)).val =
      Matrix.diagonal (fun p ↦ (signedRealDiagonal c p : ℂ)) := by
  rw [originalNativeParameterElement_coordinates, symplecticLevi_diagonal_matrix]
  congr 1
  funext p
  cases p <;> simp [nativeSignedDiagonal, signedRealDiagonal]

/-- The sign of the original grading is an actual central element of its full Levi. -/
def originalGradingSignCentral (c : Fin n → ℝ) : originalGradedLevi n c :=
  ⟨originalNativeParameterElement n (originalGradingSignVector c),
    originalFullCartan_le_gradedLevi n c
      (originalNativeFullCartanParameter n (originalGradingSignVector c)).property⟩

theorem originalGradingSignCentral_central (c : Fin n → ℝ) (Y : originalGradedLevi n c) :
    ⁅originalGradingSignCentral n c, Y⁆ = 0 := by
  have hc : ⁅originalNativeParameterElement n c, Y.val⁆ = 0 :=
    (originalNativeParameterElement_centralizer n c Y.val).mpr Y.property
  have hm := congrArg (fun X : g ↦ ((C).lie X).val) hc
  rw [(C).lie.map_lie, map_zero] at hm
  change ((C).lie (originalNativeParameterElement n c)).val * ((C).lie Y.val).val -
      ((C).lie Y.val).val * ((C).lie (originalNativeParameterElement n c)).val = 0 at hm
  rw [native_parameter_diagonal] at hm
  have hs := commute_diagonal_function ((C).lie Y.val).val (signedRealDiagonal c)
    (fun x ↦ (gradingSign x : ℝ)) (sub_eq_zero.mp hm)
  have hd : Matrix.diagonal (fun p ↦ ((gradingSign (signedRealDiagonal c p) : ℝ) : ℂ)) =
      ((C).lie (originalNativeParameterElement n (originalGradingSignVector c))).val := by
    rw [native_parameter_diagonal]
    congr 1
    funext p
    rw [signedSign]
  have hmatrix :
      ((C).lie (originalNativeParameterElement n (originalGradingSignVector c))).val *
        ((C).lie Y.val).val - ((C).lie Y.val).val *
          ((C).lie (originalNativeParameterElement n (originalGradingSignVector c))).val = 0 :=
    (congrArg (fun M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ ↦
      M * ((C).lie Y.val).val - ((C).lie Y.val).val * M) hd).symm.trans
        (sub_eq_zero.mpr hs.eq)
  have hb : ⁅(C).lie (originalNativeParameterElement n (originalGradingSignVector c)),
      (C).lie Y.val⁆ = 0 := Subtype.ext hmatrix
  have he := ((C).lie.map_lie
    (originalNativeParameterElement n (originalGradingSignVector c)) Y.val).trans hb
  exact Subtype.ext ((C).lie.injective (he.trans (map_zero (C).lie).symm))

private theorem conjugation_diagonal_function {I : Type*} [Fintype I] [DecidableEq I]
    (A Ainv : Matrix I I ℂ) (hl : Ainv * A = 1) (hr : A * Ainv = 1)
    (c : I → ℝ) (f : ℝ → ℝ)
    (h : A * Matrix.diagonal (fun i ↦ (c i : ℂ)) * Ainv =
      Matrix.diagonal (fun i ↦ (c i : ℂ))) :
    A * Matrix.diagonal (fun i ↦ (f (c i) : ℂ)) * Ainv =
      Matrix.diagonal (fun i ↦ (f (c i) : ℂ)) := by
  have he := congrArg (fun M : Matrix I I ℂ ↦ M * A) h
  simp only [Matrix.mul_assoc, hl, Matrix.mul_one] at he
  have hs := commute_diagonal_function A c f he.symm
  calc
    _ = Matrix.diagonal (fun i ↦ (f (c i) : ℂ)) * A * Ainv :=
      congrArg (fun M : Matrix I I ℂ ↦ M * Ainv) hs.eq.symm
    _ = _ := by rw [Matrix.mul_assoc, hr, Matrix.mul_one]

local notation "P" => originalSymplecticCartanPair n

/-- Every actual graded compact Levi fixes the sign of its grading,
including gradings with several distinct positive absolute levels. -/
theorem originalGradingSignCentral_fixed_all (c : Fin n → ℝ)
    (p : (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c) →ₐ[ℂ] ℂ) :
    atPoint p (originalGradedLeviPair n c).adjoint (originalGradingSignCentral n c) =
      originalGradingSignCentral n c := by
  let H := originalNativeParameterElement n c
  let Z := originalNativeParameterElement n (originalGradingSignVector c)
  let k := toConv (p.comp (compactLeviComplexRestriction n c).toAlgHom)
  let s := (C).points k
  let A := symplecticLeviGroupMatrix s
  let Ainv := symplecticLeviGroupMatrix s⁻¹
  have hl : Ainv * A = 1 := by
    simp [A, Ainv, symplecticLeviGroupMatrix, Matrix.fromBlocks_multiply,
      ← Matrix.transpose_mul, s.mul_inv, s.inv_mul]
  have hr : A * Ainv = 1 := by
    simp [A, Ainv, symplecticLeviGroupMatrix, Matrix.fromBlocks_multiply,
      ← Matrix.transpose_mul, s.mul_inv, s.inv_mul]
  have hrestriction (X : g) : atPoint p (originalCompactLeviAmbientPair n c).adjoint X =
      atPoint k.ofConv (P).adjoint X := by
    change LinearMap.tensorComponent p.toLinearMap
      (TensorProduct.map LinearMap.id (compactLeviComplexRestriction n c).toCoalgHom.toLinearMap
        ((P).adjoint.coact X)) = _
    rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
    rfl
  have hH : atPoint p (originalCompactLeviAmbientPair n c).adjoint H = H :=
    (congrArg (LinearMap.tensorComponent p.toLinearMap)
      (originalCompactLeviAdjoint_fixes_grading n c)).trans (by simp [H])
  have hfull : atPoint k.ofConv (P).adjoint H = H :=
    (hrestriction H).symm.trans hH
  have hm := ((C).adjoint k H).symm.trans
    (congrArg (fun X : g ↦ ((C).lie X).val) hfull)
  rw [native_parameter_diagonal] at hm
  have hs := conjugation_diagonal_function A Ainv hl hr (signedRealDiagonal c)
    (fun x ↦ (gradingSign x : ℝ)) hm
  have hd : Matrix.diagonal (fun p ↦ ((gradingSign (signedRealDiagonal c p) : ℝ) : ℂ)) =
      ((C).lie Z).val := by
    rw [native_parameter_diagonal]
    congr 1
    funext p
    rw [signedSign]
  have hZfull : atPoint k.ofConv (P).adjoint Z = Z := by
    apply (C).lie.injective
    apply Subtype.ext
    exact ((C).adjoint k Z).trans (hd ▸ hs)
  have hZ : atPoint p (originalCompactLeviAmbientPair n c).adjoint Z = Z :=
    (hrestriction Z).trans hZfull
  apply Subtype.ext
  exact (atPoint_natural p (originalGradedLevi n c).incl.toLinearMap
    (originalGradedLeviPair_adjoint n c)
    (originalGradingSignCentral n c)).symm.trans hZ

/-- The actual compact Levi fixes the sign-central element at every algebraic point. -/
theorem originalGradingSignCentral_fixed
    (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
    (p : (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n (signedContent μ)) →ₐ[ℂ] ℂ) :
    atPoint p (originalContentParabolic n μ hμ hc).leviPair.adjoint
      (originalGradingSignCentral n (signedContent μ)) =
        originalGradingSignCentral n (signedContent μ) :=
  originalGradingSignCentral_fixed_all n (signedContent μ) p

end ClassicalFPP.SectionFour
