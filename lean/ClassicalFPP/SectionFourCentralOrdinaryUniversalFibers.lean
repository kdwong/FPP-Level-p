import ClassicalFPP.SectionFourCentralOrdinaryComplexFiberCoalgebra

/-! The universal compact matrix is the assembly of its actual full
orthogonal fiber matrices, over the complete coefficient algebra. -/

noncomputable section

open Matrix
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

local notation "O" => centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "B" => ℂ ⊗[ℝ] O
local notation "Idx" => Fin n ⊕ Fin n

/-- Assembly commutes with extension of the real coefficient algebra. -/
theorem centralOrdinaryCompactFiberAssembly_map {R S : Type*} [CommRing R] [Algebra ℝ R]
    [CommRing S] [Algebra ℝ S] (f : R →ₐ[ℝ] S)
    (F : ∀ q : Fin (n - s), Matrix {i : Fin n // centralSplitAxis s hs i = q}
      {i : Fin n // centralSplitAxis s hs i = q} R) :
    (centralOrdinaryCompactFiberAssembly s hs F).map f =
      centralOrdinaryCompactFiberAssembly s hs (fun q ↦ (F q).map f) := by
  change Matrix.reindex _ _ ((Matrix.blockDiagonal' F).map f) = _
  rw [Matrix.blockDiagonal'_map F f (map_zero f)]
  rfl

/-- The restriction of the assembled matrix to a specified actual fiber
is precisely the matrix assigned to that fiber. -/
theorem centralOrdinaryCompactFiberAssembly_submatrix
    {R : Type*} [CommRing R] [Algebra ℝ R]
    (F : ∀ q : Fin (n - s), Matrix {i : Fin n // centralSplitAxis s hs i = q}
      {i : Fin n // centralSplitAxis s hs i = q} R) (q : Fin (n - s)) :
    (centralOrdinaryCompactFiberAssembly s hs F).submatrix Subtype.val Subtype.val = F q := by
  let e := Equiv.sigmaFiberEquiv (centralSplitAxis s hs)
  have he (i : {i : Fin n // centralSplitAxis s hs i = q}) :
      e.symm i.val = ⟨q, i⟩ := e.symm_apply_eq.mpr rfl
  ext i j
  change Matrix.blockDiagonal' F (e.symm i.val) (e.symm j.val) = F q i j
  rw [he i, he j, Matrix.blockDiagonal'_apply_eq]

private theorem real_frame_assembly :
    let C : Matrix Idx Idx O := (centralRealCartanChange s hs).val.map (algebraMap ℝ O)
    let Cinv : Matrix Idx Idx O := ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ O)
    let A := centralOrdinaryCompactFiberAssembly s hs (centralOrdinaryRealFiberCoefficient s hs)
    Cinv * centralOriginalOrdinaryGenericMatrix s hs * C = Matrix.fromBlocks A 0 0 A := by
  let C : Matrix Idx Idx O := (centralRealCartanChange s hs).val.map (algebraMap ℝ O)
  let Cinv : Matrix Idx Idx O := ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ O)
  let X := Cinv * centralOriginalOrdinaryGenericMatrix s hs * C
  let e := (Equiv.sigmaFiberEquiv (centralSplitAxis s hs)).symm
  have hF : centralOrdinaryRealFiberCoefficient s hs =
      fun q ↦ Matrix.blockDiag' (Matrix.reindex e e X.toBlocks₁₁) q := by
    funext q
    ext i j
    rfl
  have hA : X.toBlocks₁₁ =
      centralOrdinaryCompactFiberAssembly s hs (centralOrdinaryRealFiberCoefficient s hs) := by
    apply (Matrix.reindex e e).injective
    change Matrix.reindex e e X.toBlocks₁₁ =
      (Matrix.reindex e e) ((Matrix.reindex e e).symm
        (Matrix.blockDiagonal' (centralOrdinaryRealFiberCoefficient s hs)))
    rw [Equiv.apply_symm_apply, hF]
    exact centralOriginalOrdinaryCompact_positive_factor_blocks s hs
  change X = _
  calc
    X = Matrix.fromBlocks X.toBlocks₁₁ 0 0 X.toBlocks₁₁ :=
      centralOriginalOrdinaryCompact_repeated_positive_block s hs
    _ = _ := by rw [hA]

/-- The full universal compact matrix in the actual real split frame
is obtained by repeating the assembly of its actual orthogonal fibers. -/
theorem centralOrdinaryComplexFiberCoefficient_assembly :
    let C := (centralRealCartanChange s hs).val.map (algebraMap ℝ ℂ)
    let Cinv := ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ ℂ)
    let A := centralOrdinaryCompactFiberAssembly s hs (centralOrdinaryComplexFiberCoefficient s hs)
    Cinv.map (algebraMap ℂ B) * centralOriginalOrdinaryComplexGenericMatrix s hs *
      C.map (algebraMap ℂ B) = Matrix.fromBlocks A 0 0 A := by
  let f : O →ₐ[ℝ] B := Algebra.TensorProduct.includeRight
  have hconst (A : Matrix Idx Idx ℝ) :
      (A.map (algebraMap ℝ ℂ)).map (algebraMap ℂ B) =
        (A.map (algebraMap ℝ O)).map f := by
    ext i j
    change algebraMap ℂ B (A i j : ℂ) = f (algebraMap ℝ O (A i j))
    rw [f.commutes]
    exact IsScalarTower.algebraMap_apply ℝ ℂ B _
  have hA : (centralOrdinaryCompactFiberAssembly s hs
      (centralOrdinaryRealFiberCoefficient s hs)).map f =
      centralOrdinaryCompactFiberAssembly s hs (centralOrdinaryComplexFiberCoefficient s hs) := by
    rw [centralOrdinaryCompactFiberAssembly_map]
    congr 1
    funext q
    exact (centralOrdinaryComplexFiberCoefficient_baseChange s hs q).symm
  have h := congrArg (fun Z : Matrix Idx Idx O ↦ Z.map f) (real_frame_assembly s hs)
  dsimp only at h ⊢
  rw [Matrix.map_mul, Matrix.map_mul, ← hconst, ← hconst,
    Matrix.fromBlocks_map, Matrix.map_zero f (map_zero f), hA] at h
  exact h

end ClassicalFPP.SectionFour
