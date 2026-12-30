import SharedGK.Modules.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-! The power sums generate the symmetric polynomials over the complex numbers. -/
noncomputable section
open scoped Classical
open MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 510000
namespace ClassicalFPP.PowerSums
variable {ι : Type} [Fintype ι]

variable (A : Subalgebra ℂ (MvPolynomial ι ℂ))
    (h : ∀ d : ℕ, psum ι ℂ d ∈ A)

include h in
theorem elementary_mem (k : ℕ) : esymm ι ℂ k ∈ A := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 0
    · subst k
      rw [esymm_zero]
      exact A.one_mem
    have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    have he : (k : ℂ) • esymm ι ℂ k ∈ A := by
      rw [Algebra.smul_def,map_natCast,mul_esymm_eq_sum]
      refine A.mul_mem (A.pow_mem (A.neg_mem A.one_mem) _) ?_
      refine A.sum_mem fun a ha ↦ ?_
      have ha' := (Finset.mem_filter.mp ha).2
      exact A.mul_mem (A.mul_mem (A.pow_mem (A.neg_mem A.one_mem) _) (ih _ ha')) (h _)
    simpa only [inv_smul_smul₀ hk'] using A.smul_mem he (k : ℂ)⁻¹

include h in
theorem symmetric_mem {p : MvPolynomial ι ℂ} (hp : IsSymmetric p) : p ∈ A := by
  obtain ⟨q,hq⟩ := esymmAlgHom_surjective ℂ (le_refl (Fintype.card ι)) ⟨p,hp⟩
  have he : (esymmAlgHom ι ℂ (Fintype.card ι) q).val = p :=
    congrArg Subtype.val hq
  rw [← he,esymmAlgHom_apply]
  clear hq he
  induction q using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C]
    exact A.algebraMap_mem a
  | add p q hp hq =>
    rw [map_add]
    exact A.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul,aeval_X]
    exact A.mul_mem hp (elementary_mem A h _)

end ClassicalFPP.PowerSums
