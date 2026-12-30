import ClassicalFPP.ComplexCoordinateConjugation
import ClassicalFPP.ComplexPointFamily

/-! Descent of a fixed complex point to the real coordinate algebra. -/

noncomputable section
open WithConv
open scoped TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.CompactMultiplicity
open RationalComodule

variable {A B : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
local notation "C" => ℂ ⊗[ℝ] B

/-- A point of the complexification is defined over the reals exactly
when it is fixed by the coordinate conjugation. -/
theorem realPoint_of_fixed (q : WithConv ((ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ))
    (hq : (CoordinateConjugation.complexification B).point q = q) :
    ∃ p : B →ₐ[ℝ] ℝ, q.ofConv = complexPoint B p := by
  let f : B →ₐ[ℝ] ℂ :=
    (q.ofConv.restrictScalars ℝ).comp (Algebra.TensorProduct.includeRight : B →ₐ[ℝ] C)
  have hf (x : B) : ((f x).re : ℂ) = f x := by
    apply Complex.conj_eq_iff_re.mp
    have h := congrArg (fun u : WithConv ((ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ) ↦
      u.ofConv ((1 : ℂ) ⊗ₜ[ℝ] x)) hq
    simp only [CoordinateConjugation.point_apply,
      CoordinateConjugation.complexification_tmul, map_one] at h
    exact h
  let p : B →ₐ[ℝ] ℝ :=
    { toFun := fun x ↦ (f x).re
      map_zero' := by simp
      map_one' := by simp
      map_add' := by intro a b; rw [map_add, Complex.add_re]
      map_mul' := by
        intro a b
        apply Complex.ofReal_injective
        rw [hf, Complex.ofReal_mul, hf, hf, map_mul]
      commutes' := by
        intro x
        rw [f.commutes, Algebra.algebraMap_self_apply]
        rfl }
  refine ⟨p, AlgHom.ext fun a ↦ ?_⟩
  induction a using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul z b =>
    rw [complexPoint_tmul]
    have hz : z ⊗ₜ[ℝ] b = z • ((1 : ℂ) ⊗ₜ[ℝ] b) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hz, map_smul, smul_eq_mul]
    exact congrArg (z * ·) (hf b).symm

/-- A real Hopf algebra homomorphism commutes with the conjugations on
the two complexifications. -/
theorem conjugate_quotient (r : A →ₐc[ℝ] B) (x : ℂ ⊗[ℝ] A) :
    let p := Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) r
    (CoordinateConjugation.complexification B).equiv (p x) =
      p ((CoordinateConjugation.complexification A).equiv x) := by
  let p := Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) r
  dsimp only
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul z a =>
    change (CoordinateConjugation.complexification B).equiv (z ⊗ₜ[ℝ] r a) =
      p ((CoordinateConjugation.complexification A).equiv (z ⊗ₜ[ℝ] a))
    rw [CoordinateConjugation.complexification_tmul, CoordinateConjugation.complexification_tmul]
    rfl

end ClassicalFPP.CompactMultiplicity
