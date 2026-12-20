import ClassicalFPP.SectionFourCentralResidualCompactMatrix
import ClassicalFPP.SectionFourCentralOrdinaryIsotropicExterior
import ClassicalFPP.SectionFourLemma47UniversalCompactFactors
import ClassicalFPP.SectionFourPlaneDiscreteRationalCompactPoints

/-! Independent compact coordinates on the discrete planes and unpaired lines. -/

noncomputable section

open Matrix Langlands.ClassicalAndExceptionalGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open RealPlane

variable {n s : ℕ} (hs : 2 * s ≤ n)
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "Line" => centralOrdinaryLineIndices (n := n) s
local notation "Fib" => fun q : Fin (n - s) ↦ {i : Fin n // centralSplitAxis s hs i = q}
local notation "Q" => planeOrthogonalCoordinateAlgebra
local notation "M" => planeOrthogonalGenericMatrix

private theorem planePoint_orthogonal (p : Q →ₐ[ℂ] ℂ) :
    let X := planeIsotropicChange * ((M).map p) * planeIsotropicChangeInverse
    X.transpose * X = 1 := by
  have h := congrArg (fun X : Matrix (Fin 2) (Fin 2) Q ↦ X.map p)
    (bilinearStabilizerGenericMatrix_preserves planeOrthogonalIsotropicForm)
  have he (X : Matrix (Fin 2) (Fin 2) ℂ) : (X.map (algebraMap ℂ Q)).map p = X :=
    Matrix.ext fun i j ↦ p.commutes (X i j)
  simp only [Matrix.map_mul, Matrix.transpose_map, he] at h
  have he' (X : Matrix (Fin 2) (Fin 2) ℂ) : X.map (algebraMap ℂ ℂ) = X :=
    Matrix.ext fun i j ↦ Algebra.algebraMap_self_apply (X i j)
  have hh := planeIsotropicChange_reverse_preserves (B := ℂ) ((M).map p)
    (by simpa only [he', planeOrthogonalGenericMatrix] using h)
  simpa only [he'] using hh

private def compactFactors
    (p : Fin s → Q →ₐ[ℂ] ℂ) (ε : Line → ℂ) (hε : ∀ q, ε q ^ 2 = 1) :
    centralOrdinaryCompactFiberGroups s hs ℂ := by
  intro q
  by_cases hq : q.val < s
  · let e := Matrix.reindexRingEquiv ℂ (centralOrdinaryPlaneIndex s hs q hq)
    let f := p ⟨q.val, hq⟩
    let Y := planeIsotropicChange * ((M).map f) * planeIsotropicChangeInverse
    refine ⟨e Y, (Matrix.mem_orthogonalGroup_iff' _ _).mpr ?_⟩
    have ht : (e Y).transpose = e Y.transpose := rfl
    rw [ht, ← map_mul, planePoint_orthogonal f, map_one]
  · let t := ε ⟨q, Nat.le_of_not_gt hq⟩
    refine ⟨t • (1 : Matrix (Fib q) (Fib q) ℂ), (Matrix.mem_orthogonalGroup_iff' _ _).mpr ?_⟩
    have ht : t * t = 1 := by simpa only [pow_two] using hε ⟨q, Nat.le_of_not_gt hq⟩
    rw [Matrix.transpose_smul, Matrix.transpose_one, smul_mul_assoc, mul_smul_comm,
      one_mul, smul_smul, ht, one_smul]

private theorem compactFactors_has_coordinates
    (p : Fin s → Q →ₐ[ℂ] ℂ) (ε : Line → ℂ) (hε : ∀ q, ε q ^ 2 = 1) :
    let x := centralOrdinaryCompactComplexFiberPoint s hs (compactFactors hs p ε hε)
    (∀ i : Fin s, x.comp (centralOrdinaryPlaneIsotropicCoordinate s hs
        (centralOrdinaryPairedAxis s hs i) i.isLt).toAlgHom = p i) ∧
      (∀ q : Line, x (centralOrdinaryLineCharacter s hs q : O) = ε q) := by
  let F := compactFactors hs p ε hε
  let x := centralOrdinaryCompactComplexFiberPoint s hs F
  refine ⟨?_, ?_⟩
  · intro i
    let q := centralOrdinaryPairedAxis s hs i
    let e := centralOrdinaryPlaneIndex s hs q i.isLt
    let Y := planeIsotropicChange * ((M).map (p i)) * planeIsotropicChangeInverse
    have hF : (F q).val = (Matrix.reindexRingEquiv ℂ e) Y := by
      change (compactFactors hs p ε hε q).val = _
      have hq : q.val < s := i.isLt
      simp only [compactFactors, dif_pos hq]
      rfl
    have hY : (centralOrdinaryPlaneCompactCoefficient s hs q i.isLt).map x = Y := by
      have h := centralOrdinaryComplexFiberPoint_coefficient s hs F q
      rw [hF] at h
      ext j k
      have he := congrArg (fun A : Matrix (Fib q) (Fib q) ℂ ↦ A (e j) (e k)) h
      change x (centralOrdinaryComplexFiberCoefficient s hs q (e j) (e k)) =
        Y (e.symm (e j)) (e.symm (e k)) at he
      change x (centralOrdinaryComplexFiberCoefficient s hs q (e j) (e k)) = Y j k
      simpa only [Equiv.symm_apply_apply] using he
    apply bilinearStabilizerCoordinate_ext ℂ planeOrthogonalIsotropicForm
    change ((M).map (centralOrdinaryPlaneIsotropicCoordinate s hs q i.isLt)).map x = (M).map (p i)
    rw [centralOrdinaryPlaneIsotropicCoordinate_matrix, Matrix.map_mul, Matrix.map_mul, hY]
    have hc (A : Matrix (Fin 2) (Fin 2) ℂ) : (A.map (algebraMap ℂ O)).map x = A :=
      Matrix.ext fun j k ↦ x.commutes (A j k)
    rw [hc, hc]
    dsimp only [Y]
    simp only [← Matrix.mul_assoc, planeIsotropicChange_inverse_mul, Matrix.one_mul]
    rw [Matrix.mul_assoc, planeIsotropicChange_inverse_mul, Matrix.mul_one]
  · intro q
    let a := centralOrdinaryLineAxis s hs q
    have hq : ¬q.val.val < s := Nat.not_lt_of_ge q.prop
    have hF : (F q.val).val = ε q • (1 : Matrix (Fib q.val) (Fib q.val) ℂ) := by
      change (compactFactors hs p ε hε q.val).val = _
      simp only [compactFactors, dif_neg hq]
    have h := centralOrdinaryComplexFiberPoint_coefficient s hs F q.val
    rw [hF] at h
    have he := congrArg (fun A : Matrix (Fib q.val) (Fib q.val) ℂ ↦ A a a) h
    simpa only [centralOrdinaryLineCharacter, Matrix.map_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one] using he

/-- An arbitrary orthogonal point on each discrete plane and an independent
sign on each unpaired line are realized by one point of the actual ordinary
compact group. -/
theorem centralOrdinaryCompact_exists_factorPoint
    (p : Fin s → Q →ₐ[ℂ] ℂ) (ε : Line → ℂ) (hε : ∀ q, ε q ^ 2 = 1) :
    ∃ x : O →ₐ[ℂ] ℂ,
      (∀ i : Fin s, x.comp (centralOrdinaryPlaneIsotropicCoordinate s hs
        (centralOrdinaryPairedAxis s hs i) i.isLt).toAlgHom = p i) ∧
      (∀ q : Line, x (centralOrdinaryLineCharacter s hs q : O) = ε q) :=
  ⟨_, compactFactors_has_coordinates hs p ε hε⟩

/-- A point of the diagonal torus in one original inducing plane has
determinant one on that plane. Every other defining block is the identity. -/
theorem centralOrdinaryCompact_exists_singlePlanePoint (i : Fin s) (z : ℂˣ) :
    let f (j : Fin s) := if j = i then z else 1
    let q₀ := centralOrdinaryPairedAxis s hs i
    ∃ b : O →ₐ[ℂ] ℂ,
      (∀ j : Fin s, b.comp (centralOrdinaryPlaneIsotropicCoordinate s hs
        (centralOrdinaryPairedAxis s hs j) j.isLt).toAlgHom = planeOrthogonalDiagonalPoint (f j)) ∧
      (∀ q : Line, b (centralOrdinaryLineCharacter s hs q : O) = 1) ∧
      ((centralOrdinaryComplexFiberCoefficient s hs q₀).map b).det = 1 ∧
      ∀ q, q ≠ q₀ → (centralOrdinaryComplexFiberCoefficient s hs q).map b = 1 := by
  intro f q₀
  let p (j : Fin s) := planeOrthogonalDiagonalPoint (f j)
  let ε : Line → ℂ := fun _ ↦ 1
  let hε (q : Line) : ε q ^ 2 = 1 := one_pow 2
  let F := compactFactors hs p ε hε
  let b := centralOrdinaryCompactComplexFiberPoint s hs F
  have h := compactFactors_has_coordinates hs p ε hε
  refine ⟨b, h.1, h.2, ?_, ?_⟩
  · rw [centralOrdinaryComplexFiberPoint_coefficient s hs F q₀]
    let e := centralOrdinaryPlaneIndex s hs q₀ i.isLt
    change ((compactFactors hs p ε hε q₀).val).det = 1
    rw [compactFactors, dif_pos i.isLt]
    change (Matrix.reindex e e
      (planeIsotropicChange * ((M).map (p i)) * planeIsotropicChangeInverse)).det = 1
    have hz : (planeOrthogonalDiagonalMatrix (f i)).det = 1 := by
      simp [planeOrthogonalDiagonalMatrix, Matrix.det_fin_two]
    rw [Matrix.det_reindex_self, Matrix.det_mul, Matrix.det_mul, planeOrthogonalDiagonalPoint_matrix,
      hz, mul_one]
    have he : (planeIsotropicChangeInverse * planeIsotropicChange).det = 1 := by
      rw [planeIsotropicChange_inverse_mul, Matrix.det_one]
    rw [Matrix.det_mul] at he
    exact (mul_comm _ _).trans he
  · intro q hq
    rw [centralOrdinaryComplexFiberPoint_coefficient s hs F q]
    change (compactFactors hs p ε hε q).val = 1
    by_cases hq' : q.val < s
    · have hne : (⟨q.val, hq'⟩ : Fin s) ≠ i := by
        intro he
        apply hq
        apply Fin.ext
        change q.val = i.val
        exact congrArg (fun a : Fin s ↦ a.val) he
      rw [compactFactors, dif_pos hq']
      change (Matrix.reindexRingEquiv ℂ (centralOrdinaryPlaneIndex s hs q hq'))
        (planeIsotropicChange * ((M).map (p ⟨q.val, hq'⟩)) * planeIsotropicChangeInverse) = 1
      have hp : p ⟨q.val, hq'⟩ = planeOrthogonalDiagonalPoint 1 := by
        simp only [p, f, if_neg hne]
      rw [hp, planeOrthogonalDiagonalPoint_matrix]
      have hD : planeOrthogonalDiagonalMatrix 1 = 1 := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [planeOrthogonalDiagonalMatrix]
      rw [hD, Matrix.mul_one, mul_eq_one_comm.mp planeIsotropicChange_inverse_mul, map_one]
    · rw [compactFactors, dif_neg hq']
      exact one_smul ℂ _

end ClassicalFPP.SectionFour
