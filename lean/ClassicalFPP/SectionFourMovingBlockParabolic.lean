import ClassicalFPP.SectionFourMovingBlockCentralCharacter
import ClassicalFPP.SectionFourLemma47ParabolicPair

/-! The flag parabolic and Levi projection of the moving grading. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

variable {r s : ℕ} (hs : 2 * s ≤ r)

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "sp" => LieAlgebra.Symplectic.sp (Fin r) ℂ
local notation "Φ" => centralRealSplitCoordinates s hs
local notation "Line" => centralOrdinaryLineIndices (n := r) s
local notation "d" E => (centralMovingLineSplitFunctions hs E).val

/-- The moving parabolic is the stabilizer of the descending flag
of the moving grading in the original mixed symplectic coordinates. -/
def centralMovingLineParabolic (E : Finset Line) : LieSubalgebra ℂ g :=
  (lemma47SplitParabolicMatrixLie (S := ℂ) (d E)).comap (Φ).toLieHom

private theorem realSplit_diagonal (x : centralSplitFunctions s hs) :
    ((Φ) ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x)).val = Matrix.diagonal
      (fun i ↦ algebraMap ℝ ℂ (OrdinaryInduction.splitDiagonalWeights (R := ℝ) x.val i)) := by
  rw [centralRealSplitCoordinates_split]
  rw [Matrix.diagonal_neg, Matrix.fromBlocks_diagonal]
  congr
  funext i
  cases i <;> simp [OrdinaryInduction.splitDiagonalWeights]

/-- The matrix flag and the nonnegative adjoint roots give the same
parabolic subalgebra for a split grading in the original mixed frame. -/
theorem centralSplitParabolic_eq_nonnegativeAdjoint (x : centralSplitFunctions s hs) :
    (lemma47SplitParabolicMatrixLie (S := ℂ) x.val).comap (Φ).toLieHom =
      nonnegativeAdjointSubalgebra ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x) := by
  let e := symplecticComplexification (I := Fin r)
  let f := (Φ).trans e.symm
  let H := (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs x
  let H' := (1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement x.val
  have hH : f H = H' := by
    apply e.injective
    apply Subtype.ext
    change (e (e.symm ((Φ) H))).val = (e H').val
    rw [e.apply_symm_apply]
    exact (realSplit_diagonal hs x).trans (lemma47ComplexSplitElement_matrix x.val).symm
  ext X
  have h : X ∈ (lemma47SplitParabolicMatrixLie (S := ℂ) x.val).comap (Φ).toLieHom ↔ f X ∈ lemma47OriginalSplitParabolicLie r x.val := by
    change (Φ) X ∈ lemma47SplitParabolicMatrixLie (S := ℂ) x.val ↔
      e (e.symm ((Φ) X)) ∈ lemma47SplitParabolicMatrixLie (S := ℂ) x.val
    rw [e.apply_symm_apply]
  rw [h, ← lemma47_nonnegativeAdjoint_eq_splitParabolic x.val]
  change f X ∈ nonnegativeAdjointSubalgebra H' ↔ X ∈ nonnegativeAdjointSubalgebra H
  rw [← hH]
  constructor
  · intro hx
    simpa only [LieEquiv.symm_apply_apply] using map_mem_nonnegativeAdjoint f.symm (f H) hx
  · exact map_mem_nonnegativeAdjoint f H

/-- The moving parabolic is the nonnegative adjoint algebra of the moving grading. -/
theorem centralMovingLineParabolic_eq_nonnegativeAdjoint (E : Finset Line) :
    centralMovingLineParabolic hs E = nonnegativeAdjointSubalgebra (centralMovingLineGrading hs E) := by
  rw [centralMovingLineGrading_eq_realSplit]
  exact centralSplitParabolic_eq_nonnegativeAdjoint hs (centralMovingLineSplitFunctions hs E)

private theorem movingGrading_diagonal (E : Finset Line) :
    ((Φ) (centralMovingLineGrading hs E)).val = Matrix.diagonal
      (fun i ↦ algebraMap ℝ ℂ (OrdinaryInduction.splitDiagonalWeights (R := ℝ) (d E) i)) := by
  rw [centralMovingLineGrading_eq_realSplit]
  exact realSplit_diagonal hs (centralMovingLineSplitFunctions hs E)

/-- The zero adjoint degree of the moving grading is the block-diagonal
Levi of its real symplectic flag. -/
theorem centralMovingLineLevi_eq_flagLevi (E : Finset Line) :
    centralMovingLineLevi hs E =
      (lemma47SplitLeviMatrixLie (S := ℂ) (d E)).comap (Φ).toLieHom := by
  ext X
  change ⁅centralMovingLineGrading hs E, X⁆ = 0 ↔
    (Φ) X ∈ lemma47SplitLeviMatrixLie (S := ℂ) (d E)
  rw [lemma47SplitLeviMatrixLie_iff_commute, ← movingGrading_diagonal hs E]
  have h : ⁅centralMovingLineGrading hs E, X⁆ = 0 ↔
      ⁅(Φ) (centralMovingLineGrading hs E), (Φ) X⁆ = 0 := by
    rw [← (Φ).map_lie, ← (Φ).map_zero]
    exact (Φ).injective.eq_iff.symm
  rw [h]
  constructor
  · intro hx
    exact (sub_eq_zero.mp (congrArg Subtype.val hx)).symm
  · intro hx
    apply Subtype.ext
    exact sub_eq_zero.mpr hx.eq.symm

theorem centralMovingLineLevi_le_parabolic (E : Finset Line) :
    centralMovingLineLevi hs E ≤ centralMovingLineParabolic hs E := by
  rw [centralMovingLineLevi_eq_flagLevi]
  intro X hX
  exact hX.1

private def movingParabolicToMatrix (E : Finset Line) :
    centralMovingLineParabolic hs E →ₗ⁅ℂ⁆ lemma47SplitParabolicMatrixLie (S := ℂ) (d E) where
  toLinearMap := ((Φ).toLinearMap.comp (centralMovingLineParabolic hs E).incl.toLinearMap).codRestrict
    _ Subtype.property
  map_lie' {X Y} := Subtype.ext ((Φ).map_lie X.val Y.val)

/-- The moving Levi projection retains precisely the entries between
equal split eigenvalues in the original mixed frame. -/
def centralMovingLineLeviProjection (E : Finset Line) :
    centralMovingLineParabolic hs E →ₗ⁅ℂ⁆ centralMovingLineLevi hs E := by
  let f := (Φ).symm.toLieHom.comp
    ((lemma47SplitLeviMatrixLie (S := ℂ) (d E)).incl.comp
      ((lemma47SplitLeviProjection (d E)).comp (movingParabolicToMatrix hs E)))
  refine
    { toLinearMap := f.toLinearMap.codRestrict _ (fun X ↦ ?_)
      map_lie' := fun {X Y} ↦ Subtype.ext (f.map_lie X Y) }
  rw [centralMovingLineLevi_eq_flagLevi]
  change (Φ) ((Φ).symm (lemma47SplitLeviProjection (d E) (movingParabolicToMatrix hs E X)).val) ∈
    lemma47SplitLeviMatrixLie (S := ℂ) (d E)
  rw [(Φ).apply_symm_apply]
  exact (lemma47SplitLeviProjection (d E) (movingParabolicToMatrix hs E X)).property

private theorem movingProjection_matrix (E : Finset Line) (X : centralMovingLineParabolic hs E) :
    (Φ) (centralMovingLineLeviProjection hs E X).val =
      (lemma47SplitLeviProjection (d E) (movingParabolicToMatrix hs E X)).val :=
  (Φ).apply_symm_apply _

/-- The moving Levi projection restricts to the identity on the
embedded block-diagonal Levi. -/
theorem centralMovingLineLeviProjection_retraction (E : Finset Line)
    (X : centralMovingLineLevi hs E) :
    centralMovingLineLeviProjection hs E
      (LieSubalgebra.inclusion (centralMovingLineLevi_le_parabolic hs E) X) = X := by
  apply Subtype.ext
  apply (Φ).injective
  change (Φ) (centralMovingLineLeviProjection hs E
    (LieSubalgebra.inclusion (centralMovingLineLevi_le_parabolic hs E) X)).val = (Φ) X.val
  rw [movingProjection_matrix]
  have hx : (Φ) X.val ∈ lemma47SplitLeviMatrixLie (S := ℂ) (d E) := by
    exact (SetLike.ext_iff.mp (centralMovingLineLevi_eq_flagLevi hs E) X.val).mp X.property
  exact congrArg Subtype.val (lemma47SplitLeviProjection_retraction (d E) ⟨(Φ) X.val, hx⟩)

/-- The kernel of the moving Levi projection consists of the matrices
that strictly raise the split eigenvalue. -/
theorem centralMovingLineLeviProjection_ker (E : Finset Line)
    (X : centralMovingLineParabolic hs E) :
    centralMovingLineLeviProjection hs E X = 0 ↔
      ∀ i j, OrdinaryInduction.splitDiagonalWeights (R := ℝ) (d E) i ≤
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) (d E) j → ((Φ) X.val).val i j = 0 := by
  have h : lemma47SplitLeviProjection (d E) (movingParabolicToMatrix hs E X) = 0 ↔
      ∀ i j, OrdinaryInduction.splitDiagonalWeights (R := ℝ) (d E) i ≤
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) (d E) j → ((Φ) X.val).val i j = 0 :=
    lemma47SplitLeviProjection_ker (d E) (movingParabolicToMatrix hs E X)
  rw [← h]
  constructor
  · intro hx
    have hm := congrArg (fun Y : centralMovingLineLevi hs E ↦ (Φ) Y.val) hx
    rw [movingProjection_matrix] at hm
    exact Subtype.ext (hm.trans (Φ).map_zero)
  · intro hx
    apply Subtype.ext
    apply (Φ).injective
    change (Φ) (centralMovingLineLeviProjection hs E X).val = (Φ) (0 : g)
    rw [movingProjection_matrix, hx]
    exact (Φ).map_zero.symm

end ClassicalFPP.SectionFour
