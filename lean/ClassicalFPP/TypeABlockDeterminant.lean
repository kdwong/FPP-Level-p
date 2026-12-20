import ClassicalFPP.TypeABlockNormalization

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open Matrix Langlands.RealCoveringGroups
open scoped Matrix.Norms.Operator

namespace ClassicalFPP.MatrixNormalization

variable {J A D : Type*} [Fintype J] [LinearOrder J]
  [Fintype A] [LinearOrder A] [Fintype D] [LinearOrder D]

local notation "P[" e "]" => cocharacterMatrixStabilizer (B := ℝ) (typeATwoBlockWeights (e))
local notation "L[" e "]" => typeAParabolicLeviSubgroup (typeATwoBlockWeights (e))

theorem det_typeABlockRadical (e : J ≃ A ⊕ D)
    (u : (typeAParabolicLeviRetraction (typeATwoBlockWeights e)).ker) :
    u.val.val.val.det = 1 := by
  obtain ⟨X, rfl⟩ := (typeATwoBlockParabolicRadicalEquiv e).surjective u
  rw [typeATwoBlockParabolicRadicalEquiv_matrix, Matrix.det_submatrix_equiv_self,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]

theorem det_typeABlockLevi (e : J ≃ A ⊕ D) (q : GL A ℝ × GL D ℝ) :
    (typeATwoBlockLeviMulEquiv e q).val.val.det = q.1.val.det * q.2.val.det := by
  rw [typeATwoBlockLeviMulEquiv_matrix, Matrix.det_submatrix_equiv_self,
    Matrix.det_fromBlocks_zero₂₁]

/-- The full determinant is the product of the two original Levi-block determinants. -/
theorem det_eq_mul_leviBlocks (e : J ≃ A ⊕ D) (g : P[e]) :
    g.val.val.det = (leviBlocks e g).1.val.det * (leviBlocks e g).2.val.det := by
  let E := typeAParabolicSplitHomeomorph (typeATwoBlockWeights e)
  let z := E.symm g
  let s : L[e] →* P[e] := Subgroup.inclusion (show L[e] ≤ P[e] from inf_le_left)
  have hg : g = z.1.val * s z.2 := (E.apply_symm_apply g).symm
  have hl : typeATwoBlockLeviMulEquiv e (leviBlocks e g) = z.2 := by
    change typeATwoBlockLeviMulEquiv e
      ((typeATwoBlockLeviMulEquiv e).symm
        (typeAParabolicLeviRetraction (typeATwoBlockWeights e) g)) = z.2
    rw [MulEquiv.apply_symm_apply]
    rfl
  have hd : g.val.val.det = z.1.val.val.val.det * z.2.val.val.det := by
    calc
      _ = (z.1.val * s z.2).val.val.det := congrArg (fun p : P[e] ↦ p.val.val.det) hg
      _ = _ := Matrix.det_mul _ _
  rw [det_typeABlockRadical, one_mul, ← hl, det_typeABlockLevi] at hd
  exact hd

theorem logAbsDet_eq_sum_blockLog (e : J ≃ A ⊕ D) (g : P[e]) :
    (logAbsDet g.val).toAdd = (blockLog e g).toAdd.1 + (blockLog e g).toAdd.2 := by
  change Real.log g.val.val.det =
    Real.log (leviBlocks e g).1.val.det + Real.log (leviBlocks e g).2.val.det
  rw [det_eq_mul_leviBlocks, Real.log_mul
    (leviBlocks e g).1.det_ne_zero (leviBlocks e g).2.det_ne_zero]

end ClassicalFPP.MatrixNormalization
