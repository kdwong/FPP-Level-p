import ClassicalFPP.DeterminantDifferential

/-! A coordinate version of the determinant differential. -/
noncomputable section
open Matrix WithConv HopfAlgebra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace RationalComodule
variable {B : Type*} [CommRing B] [HopfAlgebra ℂ B] {ι : Type*}

open private ClassicalFPP.tangentPoint from ClassicalFPP.DeterminantDifferential

open scoped DualNumber

/-- The determinant differential at the identity, for a matrix of
regular functions on an affine algebraic group. -/
theorem determinant_differential [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι B) (hM : M.map (Bialgebra.counitAlgHom ℂ B) = 1)
    (Z : AlgebraicGroupLieAlgebra ℂ B) :
    tangentFunctional B Z M.det = ∑ i, tangentFunctional B Z (M i i) := by
  let t := tangentFunctional B Z
  let e := ClassicalFPP.tangentPoint Z
  let N := (M.map t).map (algebraMap ℂ (DualNumber ℂ))
  have hf (x : B) : (e x).fst = Coalgebra.counit x := rfl
  have hg (x : B) : (e x).snd = t x := rfl
  have h : M.map e = 1 + (ε : DualNumber ℂ) • N := by
    apply Matrix.ext
    intro i j
    apply TrivSqZeroExt.ext
    · have hc : Coalgebra.counit (R := ℂ) (M i j) = (1 : Matrix ι ι ℂ) i j :=
        congrArg (fun L ↦ L i j) hM
      simp [hf, hc, N, Matrix.one_apply, apply_ite, TrivSqZeroExt.algebraMap_eq_inl]
    · simp [hg, N, Matrix.one_apply, apply_ite, TrivSqZeroExt.algebraMap_eq_inl]
  have hdet : e M.det = (1 : DualNumber ℂ) + N.trace * ε := by
    rw [AlgHom.map_det, AlgHom.mapMatrix_apply, h, Matrix.det_one_add_smul]
    simp
  have he := congrArg TrivSqZeroExt.snd hdet
  change t M.det = ((1 : DualNumber ℂ) + N.trace * ε).snd at he
  change t M.det = ∑ i, t (M i i)
  rw [he]
  simp [N, Matrix.trace, TrivSqZeroExt.fst_sum, TrivSqZeroExt.algebraMap_eq_inl]

end RationalComodule

end ClassicalFPP
