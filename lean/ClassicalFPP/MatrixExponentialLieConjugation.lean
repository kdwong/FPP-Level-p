import ClassicalFPP.MatrixExponentialDeterminant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Matrix NormedSpace
open scoped Matrix.Norms.Operator

namespace ClassicalFPP.MatrixNormalization

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

local notation "M" => Matrix n n ℂ
local notation "N" => Matrix m m ℂ

/-- Exponentiating an infinitesimal conjugation identity gives conjugation
of the image of the original linear map. -/
theorem map_matrixExp_mulVec_eq_conj
    (r : (m → ℂ) →ₗ[ℂ] M) (A : M) (B : N)
    (h : ∀ v, r (B *ᵥ v) = A * r v - r v * A)
    (v : m → ℂ) (t : ℂ) :
    r (exp (t • B) *ᵥ v) = exp (t • A) * r v * exp (-(t • A)) := by
  let E : ℂ → M := fun s ↦ exp (s • A)
  let E' : ℂ → M := fun s ↦ exp (s • (-A))
  let F : ℂ → M := fun s ↦ r (exp (s • B) *ᵥ v)
  have hE (s : ℂ) : HasDerivAt E (A * E s) s := hasDerivAt_exp_smul_const' A s
  have hE' (s : ℂ) : HasDerivAt E' (E' s * (-A)) s := hasDerivAt_exp_smul_const (-A) s
  have hF (s : ℂ) : HasDerivAt F (A * F s - F s * A) s := by
    let q : N →L[ℂ] M :=
      (r.comp ((Matrix.mulVecBilin ℂ ℂ).flip v)).toContinuousLinearMap
    have hq := q.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const' B s)
    change HasDerivAt F (r ((B * exp (s • B)) *ᵥ v)) s at hq
    rw [← Matrix.mulVec_mulVec, h] at hq
    exact hq
  let H : ℂ → M := fun s ↦ E' s * F s * E s
  have hH (s : ℂ) : HasDerivAt H 0 s := by
    have hd : (E' s * (-A) * F s + E' s * (A * F s - F s * A)) * E s +
      (E' s * F s) * (A * E s) = 0 := by
      simp only [mul_neg, neg_mul, mul_sub, sub_mul, add_mul, mul_assoc]
      abel
    exact (((hE' s).mul (hF s)).mul (hE s)).congr_deriv hd
  have heq : H t = H 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hH s).differentiableAt) (fun s ↦ (hH s).deriv) t 0
  have hval : E' t * F t * E t = r v := by
    simpa [H, E', F, E, NormedSpace.exp_zero] using heq
  have hleft : E t * E' t = 1 := by
    change exp (t • A) * exp (t • (-A)) = 1
    rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl A).neg_right.smul_left _ |>.smul_right _),
      smul_neg, add_neg_cancel, NormedSpace.exp_zero]
  have hright : E' t * E t = 1 := by
    change exp (t • (-A)) * exp (t • A) = 1
    rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl A).neg_left.smul_left _ |>.smul_right _),
      smul_neg, neg_add_cancel, NormedSpace.exp_zero]
  have hf : E t * (E' t * F t * E t) * E' t = F t := by
    calc
      _ = (E t * E' t) * F t * (E t * E' t) := by noncomm_ring
      _ = _ := by rw [hleft, one_mul, mul_one]
  rw [hval] at hf
  change F t = E t * r v * exp (-(t • A))
  exact hf.symm.trans (by dsimp only [E']; rw [smul_neg])

/-- The value and inverse of the one-parameter subgroup defined by a
matrix are the exponentials of its two opposite parameters. -/
def matrixExpUnit (A : M) : Matrix.GeneralLinearGroup n ℂ where
  val := exp A
  inv := exp (-A)
  val_inv := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  inv_val := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_left, neg_add_cancel,
      NormedSpace.exp_zero]

/-- A sesquilinear form invariant under a matrix one-parameter subgroup is
infinitesimally invariant under its generator. -/
theorem lieInvariant_of_matrixExp_invariant
    (A : M) (b : (n → ℂ) →ₗ⋆[ℂ] (n → ℂ) →ₗ[ℂ] ℂ)
    (hb : ∀ (t : ℝ) v w, b (exp (t • A) *ᵥ v) (exp (t • A) *ᵥ w) = b v w) :
    ∀ v w, b (A *ᵥ v) w + b v (A *ᵥ w) = 0 := by
  let V := n → ℂ
  let bR : V →ₗ[ℝ] V →ₗ[ℝ] ℂ :=
    LinearMap.mk₂ ℝ (fun v w ↦ b v w)
      (by intros; simp [map_add])
      (fun c v w ↦ by
        change b ((c : ℂ) • v) w = (c : ℂ) • b v w
        have hstar : starRingEnd ℂ (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
        have hmap : b ((c : ℂ) • v) = (c : ℂ) • b v :=
          (b.map_smulₛₗ (c : ℂ) v).trans (congrArg (fun a : ℂ ↦ a • b v) hstar)
        exact congrArg (fun f : V →ₗ[ℂ] ℂ ↦ f w) hmap)
      (by intros; simp [map_add])
      (fun c v w ↦ by
        change b v ((c : ℂ) • w) = (c : ℂ) • b v w
        exact (b v).map_smul _ _)
  let B := bR.toContinuousBilinearMap
  have hcurve (v : V) : HasDerivAt (fun t : ℝ ↦ exp (t • A) *ᵥ v) (A *ᵥ v) 0 := by
    let eval : M →L[ℝ] V :=
      ((((Matrix.mulVecBilin ℂ ℂ).flip v).restrictScalars ℝ).toContinuousLinearMap)
    have he : HasDerivAt (fun t : ℝ ↦ exp (t • A)) A 0 := by
      simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
        (hasDerivAt_exp_smul_const A (0 : ℝ))
    exact eval.hasFDerivAt.comp_hasDerivAt 0 he
  intro v w
  have hB := (B.hasFDerivAt.comp_hasDerivAt 0 (hcurve v)).clm_apply (hcurve w)
  have hform : HasDerivAt (fun t : ℝ ↦ b (exp (t • A) *ᵥ v) (exp (t • A) *ᵥ w))
      (b (A *ᵥ v) w + b v (A *ᵥ w)) 0 := by
    simpa [B, bR, zero_smul, NormedSpace.exp_zero] using hB
  simp_rw [hb] at hform
  exact hform.unique (hasDerivAt_const 0 (b v w))

end ClassicalFPP.MatrixNormalization
