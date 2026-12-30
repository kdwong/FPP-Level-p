import AlgebraicFPP.SpinCompactSigns
import ClassicalFPP.SectionSevenWordAction

/-! The vector action of an even product of coordinate lifts. -/

noncomputable section
open Module CliffordAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.Axes
open SpinClifford

variable {I : Type} [Fintype I] [LinearOrder I] {c : ℕ}

theorem scalar_sign_square (s : Signs c) (i : Fin c) :
    ((s.val i).val : ℂ) * ((s.val i).val : ℂ) = 1 := by
  rcases Int.units_eq_one_or (s.val i) with h | h <;> rw [h] <;> norm_num

/-- On the selected coordinate axes the compact lift acts by the
original signs. This follows by Clifford covariance in the regular
representation of the Clifford algebra. -/
theorem signLift_vector (e : Fin c ↪ I) (s : Signs c) (i : Fin c) :
    vectorRepresentation (signLift e s) (Pi.basisFun ℂ I (e i)) =
      ((s.val i).val : ℂ) • Pi.basisFun ℂ I (e i) := by
  let F := Algebra.lmul ℂ (CliffordAlgebra (form I))
  let v := Pi.basisFun ℂ I (e i)
  let g := signLift e s
  have hmul : multiplication F (vectorRepresentation g v) =
      multiplication F (((s.val i).val : ℂ) • v) := by
    apply LinearMap.ext
    intro x
    let y := fullRepresentation F g⁻¹ x
    have hy : fullRepresentation F g y = x := by
      change (fullRepresentation F g * fullRepresentation F g⁻¹) x = x
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    have h := (ofClifford F e).coordinate_lift i s y
    rw [← full_sign_action] at h
    change multiplication F v (fullRepresentation F g y) =
      ((s.val i).val : ℂ) • fullRepresentation F g (multiplication F v y) at h
    rw [← hy, multiplication_covariant, map_smul, LinearMap.smul_apply, h,
      smul_smul, scalar_sign_square, one_smul]
  have h := LinearMap.congr_fun hmul 1
  change CliffordAlgebra.ι (form I) (vectorRepresentation g v) * 1 =
    CliffordAlgebra.ι (form I) (((s.val i).val : ℂ) • v) * 1 at h
  rw [mul_one,mul_one] at h
  exact Langlands.ClassicalAndExceptionalGroups.clifford_ι_injective_over_field (form I) h

end ClassicalFPP.SectionSeven.Axes
