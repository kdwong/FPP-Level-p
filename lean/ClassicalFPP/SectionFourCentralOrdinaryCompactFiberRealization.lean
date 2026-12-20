import ClassicalFPP.SectionFourCentralOrdinaryCompactFiberAssembly
import ClassicalFPP.SplitCompactCentralizer

/-! The original real matrix associated with an arbitrary family of
orthogonal split-axis fiber matrices. -/

noncomputable section

open Matrix Langlands.ClassicalAndExceptionalGroups
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)
  {S : Type} [CommRing S] [Algebra ℝ S]

local notation "Idx" => Fin n ⊕ Fin n
local notation "Fib" => ∀ q : Fin (n - s),
  Matrix {i : Fin n // centralSplitAxis s hs i = q}
    {i : Fin n // centralSplitAxis s hs i = q} S

/-- The orthogonal fiber family in the original real symplectic frame. -/
def centralOrdinaryCompactFiberOriginalMatrix (F : Fib) : Matrix Idx Idx S :=
  let A := centralOrdinaryCompactFiberAssembly s hs F
  let C : Matrix Idx Idx S :=
    (centralRealCartanChange s hs).val.map (algebraMap ℝ S)
  let Cinv : Matrix Idx Idx S :=
    ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ S)
  C * Matrix.fromBlocks A 0 0 A * Cinv

private theorem centralOrdinaryCompact_orthogonal_mul
    (U V : Matrix Idx Idx S)
    (hU : U.transpose * U = 1) (hV : V.transpose * V = 1) :
    (U * V).transpose * (U * V) = 1 := by
  calc
    (U * V).transpose * (U * V) =
        V.transpose * (U.transpose * U) * V := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hU, Matrix.mul_one, hV]

/-- Every assembled family of orthogonal split-axis matrices gives an
actual matrix point of the full compact ordinary Levi, including all
disconnected components. -/
theorem centralOrdinaryCompactFiberOriginalMatrix_forms
    (F : Fib) (hF : ∀ q, (F q).transpose * F q = 1) :
    let X := centralOrdinaryCompactFiberOriginalMatrix s hs F
    let H := (centralRegularRealSplit s hs).val.map (algebraMap ℝ S)
    X ∈ Matrix.symplecticGroup (Fin n) S ∧
      X.transpose * X = 1 ∧ Commute X H := by
  let A := centralOrdinaryCompactFiberAssembly s hs F
  let Y : Matrix Idx Idx S := Matrix.fromBlocks A 0 0 A
  let C : Matrix Idx Idx S :=
    (centralRealCartanChange s hs).val.map (algebraMap ℝ S)
  let Cinv : Matrix Idx Idx S :=
    ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ S)
  let D : Matrix Idx Idx S :=
    Matrix.diagonal (fun i ↦ algebraMap ℝ S (centralRegularSplitWeights s hs i))
  let H := (centralRegularRealSplit s hs).val.map (algebraMap ℝ S)
  have hA : A.transpose * A = 1 :=
    centralOrdinaryCompactFiberAssembly_orthogonal s hs F hF
  have hAc : Commute A (Matrix.diagonal
      (fun i : Fin n ↦ algebraMap ℝ S (centralRegularSplitCoefficient s hs i))) :=
    centralOrdinaryCompactFiberAssembly_commute_split s hs F
  have hD : Matrix.diagonal (OrdinaryInduction.splitDiagonalWeights
      (R := S) (centralRegularSplitCoefficient s hs)) = D := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [D, OrdinaryInduction.splitDiagonalWeights,
        centralRegularSplitWeights, Matrix.diagonal_apply, map_neg]
  have hY : Y.transpose * Matrix.J (Fin n) S * Y = Matrix.J (Fin n) S ∧
      Y.transpose * Y = 1 ∧ Y * D = D * Y := by
    have h := (OrdinaryInduction.split_compact_centralizer_iff
      (centralRegularSplitCoefficient s hs)
      (centralRegularSplitCoefficient_pos s hs) Y).mpr
        ⟨A, rfl, hA, hAc.eq⟩
    simpa only [hD] using h
  have hCsp : C ∈ Matrix.symplecticGroup (Fin n) S :=
    SymplecticGroup.map_mem (centralRealCartanChange s hs).property
      (algebraMap ℝ S)
  have hCisp : Cinv ∈ Matrix.symplecticGroup (Fin n) S :=
    SymplecticGroup.map_mem ((centralRealCartanChange s hs)⁻¹).property
      (algebraMap ℝ S)
  have hCorth : C.transpose * C = 1 := by
    have h := congrArg (fun M : Matrix Idx Idx ℝ ↦ M.map (algebraMap ℝ S))
      (centralRealCartanChange_orthogonal s hs)
    simpa only [Matrix.transpose_map, Matrix.map_mul,
      Matrix.map_one (algebraMap ℝ S) (map_zero _) (map_one _), C] using h
  have hleft : C * Cinv = 1 := by
    change (centralRealCartanChange s hs).val.map (algebraMap ℝ S) *
      ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ S) = 1
    rw [← Matrix.map_mul]
    have he := congrArg (fun Z : Matrix.symplecticGroup (Fin n) ℝ ↦
      Z.val.map (algebraMap ℝ S))
        (mul_inv_cancel (centralRealCartanChange s hs))
    simpa only [MulMemClass.coe_mul, OneMemClass.coe_one,
      Matrix.map_one (algebraMap ℝ S) (map_zero _) (map_one _)] using he
  have hright : Cinv * C = 1 := by
    change ((centralRealCartanChange s hs)⁻¹).val.map (algebraMap ℝ S) *
      (centralRealCartanChange s hs).val.map (algebraMap ℝ S) = 1
    rw [← Matrix.map_mul]
    have he := congrArg (fun Z : Matrix.symplecticGroup (Fin n) ℝ ↦
      Z.val.map (algebraMap ℝ S))
        (inv_mul_cancel (centralRealCartanChange s hs))
    simpa only [MulMemClass.coe_mul, OneMemClass.coe_one,
      Matrix.map_one (algebraMap ℝ S) (map_zero _) (map_one _)] using he
  have hCinv : Cinv = C.transpose := by
    calc
      Cinv = 1 * Cinv := (Matrix.one_mul _).symm
      _ = (C.transpose * C) * Cinv := by rw [hCorth]
      _ = C.transpose := by rw [Matrix.mul_assoc, hleft, Matrix.mul_one]
  have hCiorth : Cinv.transpose * Cinv = 1 := by
    rw [hCinv, Matrix.transpose_transpose]
    simpa only [hCinv] using hleft
  have hframe : C * D * Cinv = H := by
    have he := congrArg (fun M : Matrix Idx Idx ℝ ↦ M.map (algebraMap ℝ S))
      (centralRealCartanChange_split s hs
        (centralRegularSplitFunction s hs).val
        (centralRegularSplitFunction s hs).property)
    rw [Matrix.map_mul, Matrix.map_mul] at he
    change C * (RealMixedCartan.splitDiagonal
        (Matrix.diagonal (centralRegularSplitFunction s hs).val)).map
        (algebraMap ℝ S) * Cinv = H at he
    have hdiag : D = (RealMixedCartan.splitDiagonal
        (Matrix.diagonal (centralRegularSplitFunction s hs).val)).map
        (algebraMap ℝ S) := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        (by_cases hij : i = j <;>
          simp [D, centralRegularSplitWeights, centralRegularSplitFunction,
            RealMixedCartan.splitDiagonal, Matrix.fromBlocks, hij])
    rw [hdiag]
    exact he
  have hXsp : C * Y * Cinv ∈ Matrix.symplecticGroup (Fin n) S :=
    (Matrix.symplecticGroup (Fin n) S).mul_mem
      ((Matrix.symplecticGroup (Fin n) S).mul_mem hCsp
        (SymplecticGroup.mem_iff'.mpr hY.1)) hCisp
  have hXorth : (C * Y * Cinv).transpose * (C * Y * Cinv) = 1 :=
    centralOrdinaryCompact_orthogonal_mul (C * Y) Cinv
      (centralOrdinaryCompact_orthogonal_mul C Y hCorth hY.2.1)
      hCiorth
  have hXcomm : Commute (C * Y * Cinv) H := by
    rw [← hframe]
    change (C * Y * Cinv) * (C * D * Cinv) =
      (C * D * Cinv) * (C * Y * Cinv)
    calc
      (C * Y * Cinv) * (C * D * Cinv) =
          C * (Y * D) * Cinv := by
            simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Cinv C,
              hright, Matrix.one_mul]
      _ = C * (D * Y) * Cinv := by rw [hY.2.2]
      _ = (C * D * Cinv) * (C * Y * Cinv) := by
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Cinv C,
          hright, Matrix.one_mul]
  exact ⟨hXsp, hXorth, hXcomm⟩

theorem centralOrdinaryCompactFiberOriginalMatrix_preserves_split
    (F : Fib) (hF : ∀ q, (F q).transpose * F q = 1) :
    let X := centralOrdinaryCompactFiberOriginalMatrix s hs F
    let Φ := toSymplecticBlocks n S
      ((centralOriginalOrdinarySplitForm s hs).map (algebraMap ℝ S))
    X * Φ * X.transpose = Φ := by
  let X := centralOrdinaryCompactFiberOriginalMatrix s hs F
  let Φ := toSymplecticBlocks n S
    ((centralOriginalOrdinarySplitForm s hs).map (algebraMap ℝ S))
  have hΦ : Φ = (centralRegularRealSplit s hs).val.map (algebraMap ℝ S) := by
    change toSymplecticBlocks n S
      (((toSymplecticBlocks n ℝ).symm (centralRegularRealSplit s hs).val).map
        (algebraMap ℝ S)) = _
    rw [← toSymplecticBlocks_map]
    exact congrArg (fun M : Matrix Idx Idx ℝ ↦ M.map (algebraMap ℝ S))
      ((toSymplecticBlocks n ℝ).apply_symm_apply (centralRegularRealSplit s hs).val)
  have h := centralOrdinaryCompactFiberOriginalMatrix_forms s hs F hF
  change X * Φ * X.transpose = Φ
  rw [hΦ]
  exact (orthogonal_preserves_form_iff_commute _ _ h.2.1).mpr h.2.2

local notation "O" => centralOriginalOrdinaryCompactCoordinateAlgebra s hs

/-- The coordinate-algebra point associated with an arbitrary orthogonal
family on the actual split-axis fibers. -/
def centralOrdinaryCompactFiberRealizationPoint
    (F : Fib) (hF : ∀ q, (F q).transpose * F q = 1) : O →ₐ[ℝ] S :=
  let X := centralOrdinaryCompactFiberOriginalMatrix s hs F
  let h := centralOrdinaryCompactFiberOriginalMatrix_forms s hs F hF
  centralOriginalOrdinaryCompactEval (S := S) s hs X h.1 h.2.1
    (centralOrdinaryCompactFiberOriginalMatrix_preserves_split s hs F hF)

theorem centralOrdinaryCompactFiberRealizationPoint_matrix
    (F : Fib) (hF : ∀ q, (F q).transpose * F q = 1) :
    (centralOriginalOrdinaryGenericMatrix s hs).map
      (centralOrdinaryCompactFiberRealizationPoint s hs F hF) =
        centralOrdinaryCompactFiberOriginalMatrix s hs F := by
  exact centralOriginalOrdinaryCompactEval_matrix (S := S) s hs
    (centralOrdinaryCompactFiberOriginalMatrix s hs F)
    (centralOrdinaryCompactFiberOriginalMatrix_forms s hs F hF).1
    (centralOrdinaryCompactFiberOriginalMatrix_forms s hs F hF).2.1
    (centralOrdinaryCompactFiberOriginalMatrix_preserves_split s hs F hF)

end ClassicalFPP.SectionFour
