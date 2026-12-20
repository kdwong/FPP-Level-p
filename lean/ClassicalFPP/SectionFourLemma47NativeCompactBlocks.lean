import ClassicalFPP.SectionFourLemma47CompactCoefficients

/-! The ambient compact general linear coordinates of the split stabilizer. -/

noncomputable section

open Matrix
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 120000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private theorem upper_cayley_of_blocks {I : Type} [Fintype I] [LinearOrder I]
    (U V : Matrix I I ℂ) :
    (scalarSymplecticCayley (Matrix.fromBlocks U V (-V) U)).toBlocks₁₁ =
      U - Complex.I • V := by
  rw [scalarSymplecticCayley_apply]
  have hmap (X : Matrix (I ⊕ I) (I ⊕ I) ℂ) : X.map (algebraMap ℂ ℂ) = X := by
    ext i j
    simp
  simp only [scalarSymplecticCayleyMatrix, scalarSymplecticCayleyInverse, hmap,
    symplecticCayleyMatrix, symplecticCayleyInverse, Matrix.fromBlocks_multiply,
    Matrix.toBlocks_fromBlocks₁₁, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_add, smul_neg, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  have h := Complex.I_sq
  linear_combination (-U i j / 2) * h

theorem lemma47CompactBlocks_relation {I : Type} [Fintype I] [DecidableEq I]
    (X : Matrix (I ⊕ I) (I ⊕ I) ℂ) (hX : Commute X (Matrix.J I ℂ)) :
    X.toBlocks₂₁ = -X.toBlocks₁₂ ∧ X.toBlocks₂₂ = X.toBlocks₁₁ := by
  have h := hX.eq
  have hS : X = Matrix.fromBlocks X.toBlocks₁₁ X.toBlocks₁₂ X.toBlocks₂₁ X.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks X).symm
  rw [hS, Matrix.J] at h
  simp only [Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg,
    Matrix.neg_mul, zero_add, add_zero] at h
  have hb : X.toBlocks₁₂ = -X.toBlocks₂₁ := congrArg Matrix.toBlocks₁₁ h
  exact ⟨neg_eq_iff_eq_neg.mp hb.symm, congrArg Matrix.toBlocks₂₁ h⟩

/-- On a compact symplectic matrix the ambient general linear coordinate
is the upper block in the Cayley coordinates. -/
theorem lemma47CompactNativeUpperBlock {r : ℕ}
    (X : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) (hX : Commute X (Matrix.J (Fin r) ℂ)) :
    (scalarSymplecticCayley X).toBlocks₁₁ = X.toBlocks₁₁ - Complex.I • X.toBlocks₁₂ := by
  obtain ⟨h₁, h₂⟩ := lemma47CompactBlocks_relation X hX
  have hS := (Matrix.fromBlocks_toBlocks X).symm
  nth_rw 1 [hS]
  rw [h₁, h₂]
  exact upper_cayley_of_blocks X.toBlocks₁₁ X.toBlocks₁₂

variable {n : ℕ} {Z J : Type} [Fintype Z] [DecidableEq Z] [Fintype J] [DecidableEq J]
  (I : J → Type) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  (e : Z ⊕ Sigma I ≃ Fin n) (d : J → ℝ) (hd : ∀ j, 0 < d j) (he : Function.Injective d)

local notation "w" => lemma47SplitAxis I e d
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate w
local notation "r" => lemma47SplitCompactComplexRestriction w
local notation "G" => TauCeti.GeneralLinear.genericMatrix ℂ n
local notation "pt" => lemma47SplitCompactBlockPointsEquiv I e d hd he

private theorem nativeMatrix_of_compact (q : ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n →ₐ[ℂ] ℂ)
    (X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (hX : (compactComplexDefiningMatrix n).map q = X)
    (hJ : X ∈ Matrix.symplecticGroup (Fin n) ℂ) (hO : X.transpose * X = 1) :
    (G).map (q.comp (compactGeneralLinearCoordinateHom n)) = X.toBlocks₁₁ - Complex.I • X.toBlocks₁₂ := by
  change ((G).map (compactGeneralLinearCoordinateHom n)).map q = _
  rw [compactGeneralLinearCoordinateHom_matrix]
  change ((scalarSymplecticCayley (compactComplexDefiningMatrix n)).map q).toBlocks₁₁ = _
  rw [scalarSymplecticCayley_map, hX]
  exact lemma47CompactNativeUpperBlock X
    (scalarSymplectic_compact_commutes_J X (SymplecticGroup.mem_iff'.mp hJ) hO)

private theorem upperBlock_of_splitMatrix {U W : Type} [Fintype U] [DecidableEq U]
    [Fintype W] [DecidableEq W]
    (Y : Matrix (U ⊕ U) (U ⊕ U) ℂ) (A D : Matrix W W ℂ) :
    let E := SectionFive.quaternionicCompactBlockCoordinatesRing U W ℂ
    let Z := E.symm (Matrix.fromBlocks Y 0 0 (Matrix.fromBlocks A 0 0 D))
    Z.toBlocks₁₁ - Complex.I • Z.toBlocks₁₂ =
      Matrix.fromBlocks (Y.toBlocks₁₁ - Complex.I • Y.toBlocks₁₂) 0 0 A := by
  dsimp only
  ext (u | u) (v | v)
  · rfl
  · change (0 : ℂ) - Complex.I • 0 = 0
    simp
  · change (0 : ℂ) - Complex.I • 0 = 0
    simp
  · change A u v - Complex.I • (0 : ℂ) = A u v
    simp

private theorem nativeMatrix_of_splitBlocks
    (q : ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n →ₐ[ℂ] ℂ)
    (X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (Y : Matrix (Z ⊕ Z) (Z ⊕ Z) ℂ) (A D : Matrix (Sigma I) (Sigma I) ℂ)
    (hX : (compactComplexDefiningMatrix n).map q = X)
    (hJ : X ∈ Matrix.symplecticGroup (Fin n) ℂ) (hO : X.transpose * X = 1)
    (h : SectionFive.quaternionicCompactBlockCoordinatesRing Z (Sigma I) ℂ
        ((symplecticCoordinateReindex (S := ℂ) e).symm X) =
      Matrix.fromBlocks Y 0 0 (Matrix.fromBlocks A 0 0 D)) :
    ((G).map (q.comp (compactGeneralLinearCoordinateHom n))).submatrix e e =
      Matrix.fromBlocks (Y.toBlocks₁₁ - Complex.I • Y.toBlocks₁₂) 0 0 A := by
  let F := symplecticCoordinateReindex (S := ℂ) e
  let E := SectionFive.quaternionicCompactBlockCoordinatesRing Z (Sigma I) ℂ
  have hx := congrArg E.symm h
  rw [AlgEquiv.symm_apply_apply] at hx
  rw [nativeMatrix_of_compact q X hX hJ hO]
  change (F.symm X).toBlocks₁₁ - Complex.I • (F.symm X).toBlocks₁₂ = _
  rw [hx]
  exact upperBlock_of_splitMatrix Y A D

/-- In the ambient general linear coordinates, a point of the split
stabilizer has the residual compact block and the unchanged nonzero
orthogonal blocks. -/
theorem lemma47SplitCompact_nativeMatrix (p : B →ₐ[ℂ] ℂ) :
    let a := (pt) p
    let Y := a.val.1.val
    ((G).map ((p.comp (r).toAlgHom).comp (compactGeneralLinearCoordinateHom n))).submatrix e e =
      Matrix.fromBlocks (Y.toBlocks₁₁ - Complex.I • Y.toBlocks₁₂) 0 0
        (Matrix.blockDiagonal' (fun j ↦ (a.val.2 j).val)) := by
  let a := (pt) p
  let Y := a.val.1.val
  let q := p.comp (r).toAlgHom
  let X := (lemma47SplitCompactPointsEquiv w p).val
  have hX : (compactComplexDefiningMatrix n).map q = X := rfl
  have hp := (lemma47SplitCompactPointsEquiv w p).property
  exact nativeMatrix_of_splitBlocks I e q X Y _ _ hX hp.1 hp.2.1
    (lemma47SplitCompactBlockPointsEquiv_blockMatrix I e d hd he p)

end ClassicalFPP.SectionFour

