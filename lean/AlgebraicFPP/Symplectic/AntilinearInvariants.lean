import ClassicalFPP.AdjointTrace
import Mathlib.LinearAlgebra.Determinant

/-! Trace and determinant of operators intertwined by a conjugate-linear isomorphism. -/

noncomputable section
open Module
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 510000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.CompactMultiplicity
open private basisConjugation basisConjugation_coordinate from ClassicalFPP.AdjointTrace


theorem trace_det_antilinear {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (s : V ≃ₛₗ[starRingEnd ℂ] W)
    (A : Module.End ℂ V) (B : Module.End ℂ W) (h : ∀ x, s (A x) = B (s x)) :
    LinearMap.trace ℂ W B = conj (LinearMap.trace ℂ V A) ∧
      B.det = conj A.det := by
  classical
  let b := Module.finBasis ℂ V
  let c := basisConjugation b
  have hc (x : V) : c (c x) = x := by
    apply b.repr.injective
    ext i
    simp only [c, basisConjugation_coordinate, Complex.conj_conj]
  have hcb (i : Fin (Module.finrank ℂ V)) : c (b i) = b i := by
    apply b.repr.injective
    ext j
    by_cases e : i = j <;> simp [c, basisConjugation_coordinate, e]
  let A' : Module.End ℂ V := c.comp (A.comp c)
  let e : V ≃ₗ[ℂ] W :=
    { (s.toLinearMap.comp c : V →ₗ[ℂ] W) with
      invFun := fun x ↦ c (s.symm x)
      left_inv := by intro x; change c (s.symm (s (c x))) = x; rw [s.symm_apply_apply,hc]
      right_inv := by intro x; change s (c (c (s.symm x))) = x; rw [hc,s.apply_symm_apply] }
  have he : e.conj A' = B := by
    apply LinearMap.ext
    intro x
    change s (c (c (A (c (c (s.symm x)))))) = B x
    rw [hc,hc,h,s.apply_symm_apply]
  have hm : LinearMap.toMatrix b b A' = (LinearMap.toMatrix b b A).map (starRingEnd ℂ) := by
    ext i j
    simp only [LinearMap.toMatrix_apply,Matrix.map_apply]
    change b.repr (c (A (c (b j)))) i = conj (b.repr (A (b j)) i)
    rw [hcb]
    exact basisConjugation_coordinate b _ i
  have hd : (e.conj A').det = A'.det := LinearMap.det_conj A' e
  rw [← he,hd,LinearMap.trace_conj',LinearMap.trace_eq_matrix_trace ℂ b A',
    LinearMap.trace_eq_matrix_trace ℂ b A,← LinearMap.det_toMatrix b A',
    ← LinearMap.det_toMatrix b A,hm]
  constructor
  · simp only [Matrix.trace,Matrix.diag_apply,Matrix.map_apply,map_sum]
  exact ((starRingEnd ℂ).map_det _).symm

end ClassicalFPP.CompactMultiplicity
