import ClassicalFPP.SectionFourLemma47NativeCompactBlocks
import ClassicalFPP.SectionFourOriginalPhaseCoordinates
import ClassicalFPP.SectionFourLemma47ResidualCoordinate

/-! The compact split stabilizer in the contragredient phase used for
the original highest weights. -/

noncomputable section

open Matrix WithConv LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private theorem cayley_lower_of_blocks {I : Type} [Fintype I] [LinearOrder I]
    (U V : Matrix I I ℂ) :
    (symplecticCayleyInverse I * Matrix.fromBlocks U V (-V) U * symplecticCayleyMatrix I).toBlocks₂₂ =
      U + Complex.I • V := by
  simp only [symplecticCayleyMatrix, symplecticCayleyInverse, Matrix.fromBlocks_multiply,
    Matrix.toBlocks_fromBlocks₂₂, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, smul_add, smul_neg, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  have h := Complex.I_sq
  linear_combination (-U i j / 2) * h

variable {n : ℕ}

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp

/-- The native compact phase is the lower block in the symplectic
Cayley frame. In the original real basis it is $X_{11}+iX_{12}$. -/
theorem lemma47NativeCompactPhase_matrix
    (p : WithConv ((ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) →ₐ[ℂ] ℂ)) :
    let X := (compactComplexDefiningMatrix n).map p.ofConv
    ((originalNativeSymplecticMatrixCoordinates n).points p).val =
      X.toBlocks₁₁ + Complex.I • X.toBlocks₁₂ := by
  let g := compactSymplecticDefiningPoints n p
  let X := g.val.val
  have hX : X = (compactComplexDefiningMatrix n).map p.ofConv :=
    compactSymplecticDefiningPoints_matrix n p
  have hC := symplecticComplexCompactEquiv_conjugation g
  have hL := congrArg Matrix.toBlocks₂₂ hC
  change (symplecticCayleyInverse (Fin n) * X * symplecticCayleyMatrix (Fin n)).toBlocks₂₂ =
    ((symplecticComplexCompactEquiv g)⁻¹).val.transpose at hL
  rw [originalNativeSymplecticMatrixCoordinates_points]
  change ((symplecticComplexCompactEquiv g)⁻¹).val.transpose =
    ((compactComplexDefiningMatrix n).map p.ofConv).toBlocks₁₁ +
      Complex.I • ((compactComplexDefiningMatrix n).map p.ofConv).toBlocks₁₂
  rw [← hL, ← hX]
  have hcomm : Commute X (Matrix.J (Fin n) ℂ) :=
    scalarSymplectic_compact_commutes_J X (SymplecticGroup.mem_iff'.mp g.val.property)
      ((mem_symplecticComplexCompact_iff g.val).mp g.property)
  obtain ⟨h₁, h₂⟩ := lemma47CompactBlocks_relation X hcomm
  nth_rw 1 [← Matrix.fromBlocks_toBlocks X]
  rw [h₁, h₂]
  exact cayley_lower_of_blocks X.toBlocks₁₁ X.toBlocks₁₂

/-- The tangent formula is the same native phase as at algebraic
points. -/
theorem lemma47NativeCompactPhase_lie
    (Y : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ)
    (hY : -(symplecticComplexification Y).val.transpose = (symplecticComplexification Y).val) :
    ((originalNativeSymplecticMatrixCoordinates n).lie Y).val.toBlocks₁₁ =
      (symplecticComplexification Y).val.toBlocks₁₁ +
        Complex.I • (symplecticComplexification Y).val.toBlocks₁₂ := by
  let X := (symplecticComplexification Y).val
  let Z := symplecticCayley (symplecticComplexification Y)
  have hJ : Commute X (Matrix.J (Fin n) ℂ) := by
    have h := (symplecticComplexification Y).property
    change X ∈ skewAdjointMatricesLieSubalgebra (Matrix.J (Fin n) ℂ) at h
    rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at h
    change X.transpose * Matrix.J (Fin n) ℂ = Matrix.J (Fin n) ℂ * -X at h
    have ht : X.transpose = -X := neg_eq_iff_eq_neg.mp hY
    rw [ht, Matrix.neg_mul, Matrix.mul_neg] at h
    exact neg_injective h
  have hz : -Z.val.toBlocks₁₁.transpose = Z.val.toBlocks₂₂ := by
    have h := Z.property
    change Z.val ∈ skewAdjointMatricesLieSubalgebra (Matrix.J (Fin n) ℂ) at h
    rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at h
    change Z.val.transpose * Matrix.J (Fin n) ℂ = Matrix.J (Fin n) ℂ * -Z.val at h
    have hm := congrArg Matrix.toBlocks₁₂ h
    rw [← Matrix.fromBlocks_toBlocks Z.val] at hm
    simpa [Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg,
      Matrix.fromBlocks_multiply] using hm
  change (symplecticPhaseLieEquiv Z).val.toBlocks₁₁ =
    X.toBlocks₁₁ + Complex.I • X.toBlocks₁₂
  rw [symplecticPhaseLieEquiv_apply]
  change -Z.val.toBlocks₁₁.transpose = _
  rw [hz]
  dsimp only [Z]
  rw [symplecticCayley_apply]
  change (symplecticCayleyInverse (Fin n) * X * symplecticCayleyMatrix (Fin n)).toBlocks₂₂ = _
  obtain ⟨h₁,h₂⟩ := lemma47CompactBlocks_relation X hJ
  nth_rw 1 [← Matrix.fromBlocks_toBlocks X]
  rw [h₁,h₂]
  exact cayley_lower_of_blocks X.toBlocks₁₁ X.toBlocks₁₂

private theorem splitPhase_of_blocks {n : ℕ} {Z W : Type} [Fintype Z] [DecidableEq Z]
    [Fintype W] [DecidableEq W] (e : Z ⊕ W ≃ Fin n)
    (X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (Y : Matrix (Z ⊕ Z) (Z ⊕ Z) ℂ) (A D : Matrix W W ℂ)
    (h : SectionFive.quaternionicCompactBlockCoordinatesRing Z W ℂ
        ((symplecticCoordinateReindex (S := ℂ) e).symm X) =
      Matrix.fromBlocks Y 0 0 (Matrix.fromBlocks A 0 0 D)) :
    (X.toBlocks₁₁ + Complex.I • X.toBlocks₁₂).submatrix e e =
      Matrix.fromBlocks (Y.toBlocks₁₁ + Complex.I • Y.toBlocks₁₂) 0 0 A := by
  let F := symplecticCoordinateReindex (S := ℂ) e
  let E := SectionFive.quaternionicCompactBlockCoordinatesRing Z W ℂ
  have hx := congrArg E.symm h
  rw [AlgEquiv.symm_apply_apply] at hx
  change (F.symm X).toBlocks₁₁ + Complex.I • (F.symm X).toBlocks₁₂ = _
  rw [hx]
  ext (i | i) (j | j)
  · rfl
  · change (0 : ℂ) + Complex.I • 0 = 0
    simp
  · change (0 : ℂ) + Complex.I • 0 = 0
    simp
  · change A i j + Complex.I • (0 : ℂ) = A i j
    simp

variable {Z J : Type} [Fintype Z] [DecidableEq Z] [Fintype J] [DecidableEq J]
  (I : J → Type) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  (e : Z ⊕ Sigma I ≃ Fin n) (d : J → ℝ) (hd : ∀ j, 0 < d j) (he : Function.Injective d)

local notation "w" => lemma47SplitAxis I e d
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w
local notation "r" => lemma47SplitCompactComplexRestriction w

/-- In the native phase for the highest-weight convention, the planes
and lines have their original orthogonal blocks. The residual block
has the same native phase formula at the residual rank. -/
theorem lemma47SplitCompact_nativePhaseMatrix (p : B →ₐ[ℂ] ℂ) :
    let a := lemma47SplitCompactBlockPointsEquiv I e d hd he p
    let Y := a.val.1.val
    ((originalNativeSymplecticMatrixCoordinates n).points (toConv (p.comp (r).toAlgHom))).val.submatrix e e =
      Matrix.fromBlocks (Y.toBlocks₁₁ + Complex.I • Y.toBlocks₁₂) 0 0
        (Matrix.blockDiagonal' (fun j ↦ (a.val.2 j).val)) := by
  let a := lemma47SplitCompactBlockPointsEquiv I e d hd he p
  let q := toConv (p.comp (r).toAlgHom)
  let X := (lemma47SplitCompactPointsEquiv w p).val
  have hX : (compactComplexDefiningMatrix n).map q.ofConv = X := rfl
  have hp := lemma47NativeCompactPhase_matrix q
  dsimp only at hp
  exact (congrArg (fun A : Matrix (Fin n) (Fin n) ℂ ↦ A.submatrix e e)
    (hp.trans (congrArg (fun V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ ↦
      V.toBlocks₁₁ + Complex.I • V.toBlocks₁₂) hX))).trans
    (splitPhase_of_blocks e X a.val.1.val _ _ (lemma47SplitCompactBlockPointsEquiv_blockMatrix I e d hd he p))

/-- The residual block in the ambient highest-weight phase agrees with
the highest-weight phase on the residual factor. -/
theorem lemma47SplitResidualCoordinate_nativePhase {m : ℕ}
    (f : Z ≃ Fin m) (p : B →ₐ[ℂ] ℂ) :
    let a := lemma47SplitCompactBlockPointsEquiv I e d hd he p
    let Y := a.val.1.val
    (((originalNativeSymplecticMatrixCoordinates m).points
      (toConv (p.comp (lemma47SplitResidualCoordinate I e d hd he f).toAlgHom))).val).submatrix f f =
      Y.toBlocks₁₁ + Complex.I • Y.toBlocks₁₂ := by
  let q := toConv (p.comp (lemma47SplitResidualCoordinate I e d hd he f).toAlgHom)
  let Y := (lemma47SplitCompactBlockPointsEquiv I e d hd he p).val.1.val
  have h := lemma47NativeCompactPhase_matrix q
  dsimp only at h
  have hY : (compactComplexDefiningMatrix m).map q.ofConv = symplecticCoordinateReindex f Y :=
    lemma47SplitResidualCoordinate_point I e d hd he f p
  rw [hY] at h
  have hx := congrArg (fun X : Matrix (Fin m) (Fin m) ℂ ↦ X.submatrix f f) h
  exact hx.trans (by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply]
    change Y (.inl (f.symm (f i))) (.inl (f.symm (f j))) +
      Complex.I • Y (.inl (f.symm (f i))) (.inr (f.symm (f j))) = _
    simp only [f.symm_apply_apply] <;> rfl)

end ClassicalFPP.SectionFour
