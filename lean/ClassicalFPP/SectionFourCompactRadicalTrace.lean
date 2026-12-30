import ClassicalFPP.SectionFourOriginalNoncompactRadical
import ClassicalFPP.SectionFourFoldedNilradicalWeights
import ClassicalFPP.SectionSixRectangleTrace

/-! Native matrix coordinates and the Cartan trace of the compact radical. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct BigOperators Classical

set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
local notation "P" => originalSymplecticCartanPair n
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "F" => originalNativeCompactLieEquiv n

variable (c : Fin n → ℝ)

/-- The actual compact part of the positive graded radical. -/
def originalCompactGradedRadical : Submodule ℂ (P).k :=
  (originalGradedRadical n c).toSubmodule.comap (P).k.incl.toLinearMap

private theorem compact_matrixUnit_mem_radical (i j : Fin n) (z : ℂ)
    (hij : c j < c i) :
    ((F).symm (Matrix.single i j z)).val ∈ originalGradedRadical n c := by
  have he :
      ⁅(⟨originalNativeParameterElement n c, originalNativeParameterElement_compact n c⟩ : (P).k),
        (F).symm (Matrix.single i j z)⁆ =
      ((c i : ℂ) - (c j : ℂ)) • (F).symm (Matrix.single i j z) := by
    apply (F).injective
    change (F) ⁅(⟨originalNativeParameterElement n c,
      originalNativeParameterElement_compact n c⟩ : (P).k), (F).symm (Matrix.single i j z)⁆ =
      (F) (((c i : ℂ) - (c j : ℂ)) • (F).symm (Matrix.single i j z))
    rw [(F).map_lie, originalNativeCompactLieEquiv_parameter, (F).apply_symm_apply,
      map_smul, (F).apply_symm_apply]
    ext k l
    simp only [Ring.lie_def, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    split_ifs <;> simp_all <;> ring
  change ((F).symm (Matrix.single i j z)).val ∈ (originalGradedRadical n c).toSubmodule
  rw [originalGradedRadical_eq_gradingPart]
  apply Submodule.mem_iSup_of_mem ((c i : ℂ) - (c j : ℂ))
  apply Submodule.mem_iSup_of_mem (show 0 < ((c i : ℂ) - (c j : ℂ)).re by
    simpa using sub_pos.mpr hij)
  apply Module.End.mem_eigenspace_iff.mpr
  exact congrArg (fun X : (P).k ↦ X.val) he

/-- Membership in the actual compact radical is exactly strict positive
support for the differences of the real grading coordinates. -/
theorem originalCompactRadical_mem_iff (X : (P).k) :
    X ∈ originalCompactGradedRadical n c ↔
      ∀ i j : Fin n, ¬ c j < c i → (F) X i j = 0 := by
  constructor
  · intro hX i j hij
    have h := originalGradedRadical_matrix_support n c hX (.inl i) (.inl j) hij
    change ((originalNativeSymplecticMatrixCoordinates n).lie X.val).val (.inl i) (.inl j) = 0 at h
    rw [originalNativeCompactLieEquiv_coordinates] at h
    exact h
  · intro hX
    let L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] g :=
      (P).k.incl.toLinearMap.comp (F).symm.toLinearMap
    have he : L ((F) X) = X.val := by
      change ((F).symm ((F) X)).val = X.val
      rw [(F).symm_apply_apply]
    change X.val ∈ originalGradedRadical n c
    rw [← he, Matrix.matrix_eq_sum_single ((F) X), map_sum]
    apply (originalGradedRadical n c).sum_mem
    intro i _
    rw [map_sum]
    apply (originalGradedRadical n c).sum_mem
    intro j _
    by_cases hij : c j < c i
    · exact compact_matrixUnit_mem_radical n c i j _ hij
    · rw [hX i j hij, Matrix.single_zero, map_zero]
      exact (originalGradedRadical n c).zero_mem

/-- The native entries of the actual compact radical in its positive rectangle. -/
def originalCompactRadicalCoordinateMap :
    originalCompactGradedRadical n c →ₗ[ℂ]
      (SectionSix.NoncompactPositiveRectangle c c → ℂ) where
  toFun X p := (F) X.val p.val.1 p.val.2
  map_add' X Y := by
    funext p
    change (F) (X.val + Y.val) p.val.1 p.val.2 =
      (F) X.val p.val.1 p.val.2 + (F) Y.val p.val.1 p.val.2
    rw [map_add]
    rfl
  map_smul' z X := by
    funext p
    change (F) (z • X.val) p.val.1 p.val.2 = z * (F) X.val p.val.1 p.val.2
    rw [map_smul]
    rfl

theorem originalCompactRadicalCoordinateMap_bijective :
    Function.Bijective (originalCompactRadicalCoordinateMap n c) := by
  constructor
  · intro X Y h
    apply Subtype.ext
    apply (F).injective
    change (F) X.val = (F) Y.val
    ext i j
    by_cases hij : c j < c i
    · exact congrFun h ⟨(i, j), hij⟩
    · rw [(originalCompactRadical_mem_iff n c X.val).mp X.property i j hij,
        (originalCompactRadical_mem_iff n c Y.val).mp Y.property i j hij]
  · intro f
    let A := SectionSix.positiveRectangleFill c c f
    have hA : (F).symm A ∈ originalCompactGradedRadical n c := by
      apply (originalCompactRadical_mem_iff n c _).mpr
      intro i j hij
      rw [(F).apply_symm_apply]
      simp [A, SectionSix.positiveRectangleFill, hij]
    refine ⟨⟨(F).symm A, hA⟩, ?_⟩
    funext p
    change (F) ((F).symm A) p.val.1 p.val.2 = f p
    rw [(F).apply_symm_apply]
    simp [A, SectionSix.positiveRectangleFill, p.property]

/-- Actual compact radical coordinates, including arbitrary repeated and zero gradings. -/
def originalCompactRadicalCoordinateEquiv :
    originalCompactGradedRadical n c ≃ₗ[ℂ]
      (SectionSix.NoncompactPositiveRectangle c c → ℂ) :=
  LinearEquiv.ofBijective (originalCompactRadicalCoordinateMap n c)
    (originalCompactRadicalCoordinateMap_bijective n c)

/-- The Cartan action in the actual compact radical coordinates. -/
def originalCompactRadicalCartanAction (v : Fin n → ℂ) :
    Module.End ℂ (originalCompactGradedRadical n c) :=
  (originalCompactRadicalCoordinateEquiv n c).symm.conj
    (SectionSix.rectangleDiagonalAction c c v v)

/-- The coordinate action is the original ambient Lie bracket. -/
theorem originalCompactRadicalCartanAction_bracket (v : Fin n → ℂ)
    (X : originalCompactGradedRadical n c) :
    ((originalCompactRadicalCartanAction n c v X).val : g) =
      ⁅((F).symm (Matrix.diagonal v)).val, (X.val : g)⁆ := by
  have he : (originalCompactRadicalCartanAction n c v X).val =
      ⁅(F).symm (Matrix.diagonal v), X.val⁆ := by
    apply (F).injective
    change (F) (originalCompactRadicalCartanAction n c v X).val =
      (F) ⁅(F).symm (Matrix.diagonal v), X.val⁆
    rw [(F).map_lie, (F).apply_symm_apply]
    ext i j
    have hd : ⁅Matrix.diagonal v, (F) X.val⁆ i j =
        (v i - v j) * ((F) X.val) i j := by
      simp only [Ring.lie_def, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
      ring
    rw [hd]
    by_cases hij : c j < c i
    · have h := congrFun (show
          originalCompactRadicalCoordinateEquiv n c (originalCompactRadicalCartanAction n c v X) =
            SectionSix.rectangleDiagonalAction c c v v (originalCompactRadicalCoordinateEquiv n c X)
          from (originalCompactRadicalCoordinateEquiv n c).apply_symm_apply _) ⟨(i, j), hij⟩
      exact h
    · rw [(originalCompactRadical_mem_iff n c _).mp
        (originalCompactRadicalCartanAction n c v X).property i j hij,
        (originalCompactRadical_mem_iff n c X.val).mp X.property i j hij, mul_zero]
  exact congrArg (fun Y : (P).k ↦ Y.val) he

private theorem compact_rectangle_weight_sum (v : Fin n → ℂ) :
    (∑ i : Fin n, ∑ j : Fin n, if c j < c i then v i - v j else 0) =
      ∑ i : Fin n, ((∑ j : Fin n, gradingSign (c i - c j) : ℤ) : ℂ) * v i := by
  have hp (i j : Fin n) : (if c j < c i then v i - v j else 0) =
      (if c j < c i then v i else 0) - (if c j < c i then v j else 0) := by
    split_ifs <;> simp
  have hs (i j : Fin n) :
      (if c j < c i then v i else 0) - (if c i < c j then v i else 0) =
        (gradingSign (c i - c j) : ℂ) * v i := by
    rcases lt_trichotomy (c i) (c j) with h | h | h
    · simp [gradingSign, h, not_lt.mpr h.le, not_lt.mpr (sub_nonpos.mpr h.le), sub_neg.mpr h]
    · simp [h, gradingSign]
    · simp [gradingSign, h, not_lt.mpr h.le, sub_pos.mpr h]
  simp_rw [hp, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j : Fin n ↦ if c j < c i then v j else 0)]
  simp_rw [← Finset.sum_sub_distrib, hs]
  simp only [Int.cast_sum, Finset.sum_mul]

/-- The trace of the actual compact radical Cartan action. -/
theorem originalCompactRadicalCartanAction_trace (v : Fin n → ℂ) :
    LinearMap.trace ℂ (originalCompactGradedRadical n c)
      (originalCompactRadicalCartanAction n c v) =
      ∑ i : Fin n, ((∑ j : Fin n, gradingSign (c i - c j) : ℤ) : ℂ) * v i := by
  rw [originalCompactRadicalCartanAction, LinearMap.trace_conj',
    SectionSix.rectangleDiagonalAction_trace, SectionSix.rectangle_weight_sum_eq_ite]
  exact compact_rectangle_weight_sum n c v

end ClassicalFPP.SectionFour
