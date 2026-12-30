import SharedGK.Modules.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Innerness of automorphisms of a full matrix algebra. -/

noncomputable section
open Matrix
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 440000
namespace ClassicalFPP

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
local notation "Mat" => Matrix ι ι ℂ

private theorem conjugating_matrix_isUnit
    (e : (Mat) ≃ₗ[ℂ] (Mat)) (G : Mat) (he : ∀ A, e A * G = G * A)
    (i a : ι) (h : G a i ≠ 0) : IsUnit G := by
  have ker (v : ι → ℂ) (hv : G *ᵥ v = 0) : v = 0 := by
    ext j
    have hf : (e (single i j 1) * G) *ᵥ v = (G * single i j 1) *ᵥ v := by rw [he]
    rw [← mulVec_mulVec,← mulVec_mulVec,hv,mulVec_zero,single_mulVec_eq,one_mul,
        mulVec_smul,mulVec_single_one] at hf
    have ht : v j * G a i = 0 := congrFun hf.symm a
    exact (mul_eq_zero.mp ht).resolve_right h
  apply mulVec_injective_iff_isUnit.mp
  intro x y hxy
  exact sub_eq_zero.mp (ker (x-y) (by rw [mulVec_sub,hxy,sub_self]))

/-- Every complex linear multiplicative automorphism of a full matrix
algebra is conjugation by an invertible matrix. -/
theorem inner_of_matrix_mul (e : (Mat) ≃ₗ[ℂ] (Mat))
    (hm : ∀ A B, e (A * B) = e A * e B) :
    ∃ g : (Mat)ˣ, ∀ Z, e Z = g.val * Z * (↑g⁻¹ : Mat) := by
  classical
  let i := Classical.arbitrary ι
  obtain ⟨a,b,hab⟩ : ∃ a b, e (single i i 1) a b ≠ 0 := by
    by_contra! hz
    have h : single i i (1 : ℂ) = (0 : Mat) :=
      e.injective (by rw [map_zero]; exact Matrix.ext hz)
    have hx := congrArg (fun M : Mat ↦ M i i) h
    simp at hx
  let G : Mat := Matrix.of fun x j ↦ e (single j i 1) x b
  have hu (j k : ι) : e (single j k 1) * G = G * single j k 1 := by
    ext x y
    change (e (single j k 1) * e (single y i 1)) x b = _
    rw [← hm]
    by_cases h : y = k
    · subst y
      rw [single_mul_single_same,one_mul,mul_single_apply_same,mul_one]
      rfl
    · rw [single_mul_single_of_ne _ _ _ _ (Ne.symm h),map_zero,
        mul_single_apply_of_ne _ _ _ _ _ h,Matrix.zero_apply]
  have he (A : Mat) : e A * G = G * A := by
    refine Matrix.induction_on A ?_ ?_
    · intro B C hb hc
      rw [map_add,add_mul,mul_add,hb,hc]
    · intro j k c
      have heq : single j k c = c • single j k (1 : ℂ) := by
        rw [Matrix.smul_single,smul_eq_mul,mul_one]
      rw [heq,map_smul,smul_mul_assoc,mul_smul_comm,hu]
  have hG := conjugating_matrix_isUnit e G he i a hab
  refine ⟨hG.unit,fun Z ↦ ?_⟩
  change e Z = G * Z * (↑(hG.unit)⁻¹ : Mat)
  rw [← he]
  exact (Units.mul_inv_cancel_right (e Z) hG.unit).symm

end ClassicalFPP
