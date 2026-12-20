import ClassicalFPP.SectionFiveQuaternionicComplexType
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! The original quaternionic Hermitian form in complex symplectic coordinates. -/

noncomputable section
open scoped Quaternion
open Matrix

namespace ClassicalFPP.SectionFive

def quaternionComplexCoordinates : ℍ ≃ₗ[ℂ] ℂ × ℂ where
  toFun q := (⟨q.re, q.imI⟩, ⟨q.imJ, -q.imK⟩)
  invFun z := ⟨z.1.re, z.1.im, z.2.re, -z.2.im⟩
  left_inv q := by ext <;> simp
  right_inv z := by ext <;> simp
  map_add' q r := by apply Prod.ext <;> apply Complex.ext <;> simp [add_comm]
  map_smul' z q := by
    apply Prod.ext <;> apply Complex.ext <;> simp [endQuaternionComplex_smul, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul, Complex.mul_re, Complex.mul_im] <;> ring

@[simp] theorem quaternionComplexCoordinates_fst (q : ℍ) :
    (quaternionComplexCoordinates q).1 = (⟨q.re, q.imI⟩ : ℂ) := rfl

@[simp] theorem quaternionComplexCoordinates_snd (q : ℍ) :
    (quaternionComplexCoordinates q).2 = (⟨q.imJ, -q.imK⟩ : ℂ) := rfl

theorem quaternionComplexCoordinates_star_mul (q r : ℍ) :
    quaternionComplexCoordinates (star q * r) =
      (star (quaternionComplexCoordinates q).1 * (quaternionComplexCoordinates r).1 +
        star (quaternionComplexCoordinates q).2 * (quaternionComplexCoordinates r).2,
       (quaternionComplexCoordinates q).1 * (quaternionComplexCoordinates r).2 -
        (quaternionComplexCoordinates q).2 * (quaternionComplexCoordinates r).1) := by
  apply Prod.ext <;> apply Complex.ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, Complex.mul_re, Complex.mul_im] <;> ring

def endQuaternionCoordinates (d : ℕ) :
    (PiLp 2 fun _ : Fin d ↦ ℍ) ≃ₗ[ℂ] (Fin d ⊕ Fin d → ℂ) where
  toFun w := Sum.elim (fun i ↦ (quaternionComplexCoordinates (w i)).1)
    (fun i ↦ (quaternionComplexCoordinates (w i)).2)
  invFun z := WithLp.toLp 2 fun i ↦ quaternionComplexCoordinates.symm (z (.inl i), z (.inr i))
  left_inv w := by
    apply PiLp.ext
    intro i
    exact quaternionComplexCoordinates.symm_apply_apply (w i)
  right_inv z := by
    funext s
    cases s with
    | inl i => exact congrArg Prod.fst (quaternionComplexCoordinates.apply_symm_apply _)
    | inr i => exact congrArg Prod.snd (quaternionComplexCoordinates.apply_symm_apply _)
  map_add' u v := by
    funext s
    cases s with
    | inl i => exact congrArg Prod.fst (quaternionComplexCoordinates.map_add (u i) (v i))
    | inr i => exact congrArg Prod.snd (quaternionComplexCoordinates.map_add (u i) (v i))
  map_smul' c u := by
    funext s
    cases s with
    | inl i => exact congrArg Prod.fst (quaternionComplexCoordinates.map_smul c (u i))
    | inr i => exact congrArg Prod.snd (quaternionComplexCoordinates.map_smul c (u i))

@[simp] theorem endQuaternionCoordinates_inl {d : ℕ} (w : PiLp 2 fun _ : Fin d ↦ ℍ) (i : Fin d) :
    endQuaternionCoordinates d w (.inl i) = (quaternionComplexCoordinates (w i)).1 := rfl

@[simp] theorem endQuaternionCoordinates_inr {d : ℕ} (w : PiLp 2 fun _ : Fin d ↦ ℍ) (i : Fin d) :
    endQuaternionCoordinates d w (.inr i) = (quaternionComplexCoordinates (w i)).2 := rfl

theorem endQuaternionCoordinates_hermitian {d : ℕ} (z w : PiLp 2 fun _ : Fin d ↦ ℍ) :
    quaternionComplexCoordinates
      (endQuaternionHermitian (endQuaternionTuple.symm z) (endQuaternionTuple.symm w)) =
      (star (endQuaternionCoordinates d z) ⬝ᵥ endQuaternionCoordinates d w,
       -(endQuaternionCoordinates d z ⬝ᵥ (Matrix.J (Fin d) ℂ).mulVec
         (endQuaternionCoordinates d w))) := by
  simp only [endQuaternionHermitian, endQuaternionTuple_symm_apply, map_sum,
    quaternionComplexCoordinates_star_mul]
  apply Prod.ext
  · change (LinearMap.fst ℂ ℂ ℂ) _ = _
    rw [map_sum]
    simp [dotProduct, Fintype.sum_sum_type, Finset.sum_add_distrib]
  · change (LinearMap.snd ℂ ℂ ℂ) _ = _
    rw [map_sum]
    simp [dotProduct, Matrix.J, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, Fintype.sum_sum_type,
      Finset.sum_sub_distrib, sub_eq_add_neg, Finset.sum_add_distrib]
    ring

end ClassicalFPP.SectionFive
