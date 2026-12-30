import AlgebraicFPP.OrthogonalBasisEntries

/-! The column lengths of the two isotropic basis vectors of a
real rotation plane are the square root of two and its inverse. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionSix
open CompactFactor

variable (E I F K : Type) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
local notation "opp" => orthogonalCompactOpposite E I F K

def planeLength : ℂˣ := Units.mk0 (↑(Real.sqrt 2) : ℂ) (by
  exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2))))

theorem planeLength_square : (planeLength : ℂ)^2 = 2 := by
  change (↑(Real.sqrt 2) : ℂ)^2 = 2
  exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

theorem planeLength_real : conj (planeLength : ℂ) = (planeLength : ℂ) :=
  Complex.conj_ofReal _

def rowLength : CompactRowIndex E I → ℂˣ :=
  Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ planeLength) (fun _ ↦ planeLength⁻¹))

theorem rowLength_real (i : CompactRowIndex E I) :
    conj (rowLength E I i : ℂ) = (rowLength E I i : ℂ) := by
  rcases i with i|i|i <;> simp [rowLength,planeLength_real]

theorem compactRowBasis_adjoint (i j : CompactRowIndex E I) :
    conj (compactRowBasis E I j i) =
      (rowLength E I i : ℂ)^2 * compactRowBasisInverse E I i j := by
  rcases i with i|i|i <;> rcases j with j|j|j <;>
    simp [compactRowBasis,compactRowBasisInverse,compactPairBasis,compactPairBasisInverse,
      Matrix.fromBlocks,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
      rowLength,inv_pow,planeLength_square,eq_comm] <;>
    split_ifs <;> simp [Complex.conj_I, map_ofNat] <;> ring

def signatureLength : OrthogonalCompactIndex E I F K → ℂˣ :=
  Sum.elim (rowLength E I) (rowLength F K)

theorem signatureLength_real (i : OrthogonalCompactIndex E I F K) :
    conj (signatureLength E I F K i : ℂ) = (signatureLength E I F K i : ℂ) := by
  cases i with
  | inl i => exact rowLength_real E I i
  | inr i => exact rowLength_real F K i

theorem orthogonalCompactBasis_adjoint (i j : OrthogonalCompactIndex E I F K) :
    conj (orthogonalCompactBasis E I F K j i) =
      (signatureLength E I F K i : ℂ)^2 * orthogonalCompactBasisInverse E I F K i j := by
  cases i <;> cases j <;>
    simp [orthogonalCompactBasis,orthogonalCompactBasisInverse,Matrix.fromBlocks,signatureLength,
      Matrix.smul_apply,smul_eq_mul,compactRowBasis_adjoint] <;> ring

end ClassicalFPP.SectionSix
