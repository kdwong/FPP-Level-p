import ClassicalFPP.SectionSixSpinCompactCharacter
import Mathlib.Algebra.Central.End

/-! The explicit Clifford lift of the exterior action of an invertible
unitary matrix, with its prescribed square-root determinant. -/

noncomputable section
open Module CliffordAlgebra Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups
open scoped Classical
set_option maxRecDepth 2048
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

private theorem spinPolarizationContraction_basis (n : ℕ) (i : Fin n) :
    spinPolarizationContraction n (Pi.basisFun ℂ (Fin n) i) = (Pi.basisFun ℂ (Fin n)).coord i := by
  apply (Pi.basisFun ℂ (Fin n)).ext
  intro j
  rw [spinPolarizationContraction_apply]
  simp [Pi.basisFun_apply, Pi.single_apply, eq_comm]

/-- The original polarized Clifford action is an algebra isomorphism
onto the full endomorphism algebra of the actual exterior space. -/
def spinPolarizationCliffordEquiv (n : ℕ) :
    CliffordAlgebra (spinPolarizationForm n) ≃ₐ[ℂ] Module.End ℂ (ExteriorAlgebra ℂ (Fin n → ℂ)) :=
  cliffordExteriorActionEquiv (Pi.basisFun ℂ (Fin n))
    (((Pi.basisFun ℂ (Fin n)).prod (Pi.basisFun ℂ (Fin n))).reindex finSumFinEquiv) (by simp; omega)
    (spinPolarizationForm n) (spinPolarizationCliffordAction n)
    (fun i ↦ ⟨CliffordAlgebra.ι (spinPolarizationForm n) (Pi.basisFun ℂ (Fin n) i, 0),
      spinPolarizationCliffordAction_creation n _⟩)
    (fun i ↦ ⟨CliffordAlgebra.ι (spinPolarizationForm n) (0, Pi.basisFun ℂ (Fin n) i), by
      change spinPolarizationCliffordAction n (CliffordAlgebra.ι (spinPolarizationForm n)
        (0, Pi.basisFun ℂ (Fin n) i)) = _
      rw [spinPolarizationCliffordAction_annihilator, spinPolarizationContraction_basis]⟩)

theorem spinPolarizationCliffordEquiv_apply (n : ℕ) (a : CliffordAlgebra (spinPolarizationForm n)) :
    spinPolarizationCliffordEquiv n a = spinPolarizationCliffordAction n a := rfl

private def exteriorMatrixMonoidHom (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →* Module.End ℂ (ExteriorAlgebra ℂ (Fin n → ℂ)) where
  toFun A := (ExteriorAlgebra.map (Matrix.toLin' A)).toLinearMap
  map_one' := by
    rw [Matrix.toLin'_one, ExteriorAlgebra.map_id]
    rfl
  map_mul' A B := by
    change _ = ((ExteriorAlgebra.map (Matrix.toLin' A)).comp (ExteriorAlgebra.map (Matrix.toLin' B))).toLinearMap
    rw [ExteriorAlgebra.map_comp_map, ← Matrix.toLin'_mul]

/-- The Clifford unit whose entire exterior action is z^{-1} times
the exterior action of A. No reality or norm-one assertion is assumed. -/
def polarizedCliffordLift (n : ℕ) (A : (Matrix (Fin n) (Fin n) ℂ)ˣ) (z : ℂˣ) :
    (CliffordAlgebra (spinPolarizationForm n))ˣ :=
  (Units.map (algebraMap ℂ (CliffordAlgebra (spinPolarizationForm n))).toMonoidHom) z⁻¹ *
    (Units.map (spinPolarizationCliffordEquiv n).symm.toMonoidHom)
      ((Units.map (exteriorMatrixMonoidHom n)) A)

theorem polarizedCliffordLift_action (n : ℕ) (A : (Matrix (Fin n) (Fin n) ℂ)ˣ) (z : ℂˣ)
    (x : ExteriorAlgebra ℂ (Fin n → ℂ)) :
    spinPolarizationCliffordAction n (polarizedCliffordLift n A z : CliffordAlgebra (spinPolarizationForm n)) x =
      (z : ℂ)⁻¹ • ExteriorAlgebra.map (Matrix.toLin' (A : Matrix (Fin n) (Fin n) ℂ)) x := by
  rw [← spinPolarizationCliffordEquiv_apply]
  change (spinPolarizationCliffordEquiv n)
    (algebraMap ℂ (CliffordAlgebra (spinPolarizationForm n)) (z⁻¹ : ℂˣ) *
      (spinPolarizationCliffordEquiv n).symm (exteriorMatrixMonoidHom n A.val)) x = _
  rw [map_mul, AlgEquiv.commutes, AlgEquiv.apply_symm_apply]
  change ((z⁻¹ : ℂˣ) : ℂ) • ExteriorAlgebra.map (Matrix.toLin' A.val) x = _
  rw [Units.val_inv_eq_inv_val]

theorem polarizedCliffordLift_vacuum (n : ℕ) (A : (Matrix (Fin n) (Fin n) ℂ)ˣ) (z : ℂˣ) :
    spinPolarizationCliffordAction n (polarizedCliffordLift n A z : CliffordAlgebra (spinPolarizationForm n)) 1 =
      (z : ℂ)⁻¹ • (1 : ExteriorAlgebra ℂ (Fin n → ℂ)) := by
  rw [polarizedCliffordLift_action, map_one]

theorem polarizedCliffordLift_top (n : ℕ) (A : (Matrix (Fin n) (Fin n) ℂ)ˣ) (z : ℂˣ) :
    spinPolarizationCliffordAction n (polarizedCliffordLift n A z : CliffordAlgebra (spinPolarizationForm n))
        (spinTopVector n) = ((z : ℂ)⁻¹ * (A : Matrix (Fin n) (Fin n) ℂ).det) • spinTopVector n := by
  rw [polarizedCliffordLift_action, spinTopVector_map, smul_smul]

theorem polarizedCliffordLift_creation (n : ℕ) (A : (Matrix (Fin n) (Fin n) ℂ)ˣ) (z : ℂˣ)
    (v : Fin n → ℂ) :
    (polarizedCliffordLift n A z : CliffordAlgebra (spinPolarizationForm n)) *
        CliffordAlgebra.ι (spinPolarizationForm n) (v, 0) =
      CliffordAlgebra.ι (spinPolarizationForm n) (Matrix.mulVec A.val v, 0) *
        (polarizedCliffordLift n A z : CliffordAlgebra (spinPolarizationForm n)) := by
  apply (spinPolarizationCliffordEquiv n).injective
  simp only [spinPolarizationCliffordEquiv_apply]
  rw [map_mul, map_mul, spinPolarizationCliffordAction_creation,
    spinPolarizationCliffordAction_creation]
  apply LinearMap.ext
  intro x
  simp only [Module.End.mul_apply, LinearMap.mulLeft_apply, polarizedCliffordLift_action,
    map_mul, ExteriorAlgebra.map_apply_ι, Matrix.toLin'_apply, mul_smul_comm, smul_mul_assoc]

private theorem exteriorMap_contraction (n : ℕ) (f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (d : Module.Dual ℂ (Fin n → ℂ)) (x : ExteriorAlgebra ℂ (Fin n → ℂ)) :
    CliffordAlgebra.contractLeft d (ExteriorAlgebra.map f x) =
      ExteriorAlgebra.map f (CliffordAlgebra.contractLeft (d.comp f) x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap c => rw [AlgHom.commutes, CliffordAlgebra.contractLeft_algebraMap,
      CliffordAlgebra.contractLeft_algebraMap, map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x v hx =>
    rw [map_mul, ExteriorAlgebra.map_apply_ι, CliffordAlgebra.contractLeft_ι_mul,
      hx, CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, map_mul,
      ExteriorAlgebra.map_apply_ι]
    rfl

theorem polarizedCliffordLift_annihilator (n : ℕ) (A : (Matrix (Fin n) (Fin n) ℂ)ˣ) (z : ℂˣ)
    (w v : Fin n → ℂ)
    (hv : spinPolarizationContraction n v =
      (spinPolarizationContraction n w).comp (Matrix.toLin' (A⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).val)) :
    (polarizedCliffordLift n A z : CliffordAlgebra (spinPolarizationForm n)) *
        CliffordAlgebra.ι (spinPolarizationForm n) (0, w) =
      CliffordAlgebra.ι (spinPolarizationForm n) (0, v) *
        (polarizedCliffordLift n A z : CliffordAlgebra (spinPolarizationForm n)) := by
  have hd : (spinPolarizationContraction n v).comp (Matrix.toLin' A.val) = spinPolarizationContraction n w := by
    rw [hv, LinearMap.comp_assoc, ← Matrix.toLin'_mul, Units.inv_mul, Matrix.toLin'_one, LinearMap.comp_id]
  apply (spinPolarizationCliffordEquiv n).injective
  simp only [spinPolarizationCliffordEquiv_apply]
  rw [map_mul, map_mul, spinPolarizationCliffordAction_annihilator,
    spinPolarizationCliffordAction_annihilator]
  apply LinearMap.ext
  intro x
  simp only [Module.End.mul_apply, polarizedCliffordLift_action, map_smul]
  rw [exteriorMap_contraction, hd]

end ClassicalFPP.SectionSix
