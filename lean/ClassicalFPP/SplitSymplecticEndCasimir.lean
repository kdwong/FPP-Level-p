import SharedGK.Modules.Basic
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic

noncomputable section

open MvPolynomial
open scoped BigOperators

namespace ClassicalFPP.SplitSymplecticEnd

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "P" => MvPolynomial I ℂ

/-- The canonical inclusion of the defining representation into its symmetric
square tensored with its dual, on homogeneous linear polynomials and before
the common determinant twist. -/
def tensorInclusion (p : P) (i : I) : P := X i * p

/-- The tensor Casimir on polynomial coordinates of the symmetric square
tensored with the determinant twist of the dual. The two terms are the
scalar and contragredient parts of the dual matrix-unit action. -/
def tensorCasimir (A : ℂ) (f : I → P) (i : I) : P :=
  ∑ a, ∑ b, ((if a = b then C A * X a * pderiv b (f i) else 0) -
    (if i = a then X a * pderiv b (f b) else 0))

theorem tensorCasimir_eq (A : ℂ) (f : I → P) (i : I) :
    tensorCasimir A f i = C A * (∑ a, X a * pderiv a (f i)) -
      X i * ∑ a, pderiv a (f a) := by
  simp only [tensorCasimir, Finset.sum_sub_distrib]
  simp [← Finset.mul_sum, mul_assoc]

theorem tensorInclusion_euler (p : P) (hp : p.IsHomogeneous 1) (i : I) :
    (∑ a, X a * pderiv a (tensorInclusion p i)) = 2 * tensorInclusion p i := by
  simpa [tensorInclusion, nsmul_eq_mul] using
    ((isHomogeneous_X ℂ i).mul hp).sum_X_mul_pderiv

omit [DecidableEq I] in
theorem tensorInclusion_divergence (p : P) (hp : p.IsHomogeneous 1) :
    (∑ a, pderiv a (tensorInclusion p a)) = C ((Fintype.card I : ℂ) + 1) * p := by
  simp only [tensorInclusion, pderiv_mul, pderiv_X_self, one_mul,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ]
  rw [hp.sum_X_mul_pderiv]
  simp [nsmul_eq_mul, add_mul]

/-- The lower tensor-Casimir eigenvalue in Lemma 4.8, with the dimension
equal to the determinant exponent. -/
theorem tensorCasimir_on_inclusion (p : P) (hp : p.IsHomogeneous 1) (i : I) :
    tensorCasimir (Fintype.card I : ℂ) (tensorInclusion p) i =
      C ((Fintype.card I : ℂ) - 1) * tensorInclusion p i := by
  rw [tensorCasimir_eq, tensorInclusion_euler p hp, tensorInclusion_divergence p hp]
  simp only [tensorInclusion, map_sub, map_add, map_one]
  ring

/-- The rational Casimir expression used for the lower Pieri component. -/
def endComponent (f : I → P) (i : I) : P :=
  C (((Fintype.card I : ℂ) + 1)⁻¹) *
    (C (2 * (Fintype.card I : ℂ)) * f i - tensorCasimir (Fintype.card I : ℂ) f i)

omit [DecidableEq I] in
theorem dimension_add_one_ne_zero : (Fintype.card I : ℂ) + 1 ≠ 0 := by
  exact_mod_cast Nat.succ_ne_zero (Fintype.card I)

theorem endComponent_on_inclusion (p : P) (hp : p.IsHomogeneous 1) (i : I) :
    endComponent (tensorInclusion p) i = tensorInclusion p i := by
  rw [endComponent, tensorCasimir_on_inclusion p hp]
  have h := dimension_add_one_ne_zero (I := I)
  have hc : C (((Fintype.card I : ℂ) + 1)⁻¹) * C ((Fintype.card I : ℂ) + 1) = (1 : P) := by
    rw [← map_mul, inv_mul_cancel₀ h, map_one]
  calc
    _ = (C (((Fintype.card I : ℂ) + 1)⁻¹) *
        C ((Fintype.card I : ℂ) + 1)) * tensorInclusion p i := by
      simp only [map_mul, map_sub, map_add, map_one, map_ofNat]
      ring
    _ = _ := by rw [hc, one_mul]

theorem endComponent_eq (f : I → P) (hf : ∀ i, (f i).IsHomogeneous 2) :
    endComponent f = tensorInclusion
      (C (((Fintype.card I : ℂ) + 1)⁻¹) * ∑ a, pderiv a (f a)) := by
  funext i
  rw [endComponent, tensorCasimir_eq, (hf i).sum_X_mul_pderiv]
  simp only [tensorInclusion, nsmul_eq_mul, map_mul, map_ofNat]
  ring

omit [DecidableEq I] in
theorem divergence_homogeneous (f : I → P) (hf : ∀ i, (f i).IsHomogeneous 2) :
    (∑ a, pderiv a (f a)).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun a _ => (hf a).pderiv

/-- The Casimir expression is an actual projection on quadratic tensors. -/
theorem endComponent_idempotent (f : I → P) (hf : ∀ i, (f i).IsHomogeneous 2) :
    endComponent (endComponent f) = endComponent f := by
  rw [endComponent_eq f hf]
  funext i
  exact endComponent_on_inclusion _ ((divergence_homogeneous f hf).C_mul _) i

theorem endComponent_eigenvalue (f : I → P) (hf : ∀ i, (f i).IsHomogeneous 2) (i : I) :
    tensorCasimir (Fintype.card I : ℂ) (endComponent f) i =
      C ((Fintype.card I : ℂ) - 1) * endComponent f i := by
  rw [endComponent_eq f hf]
  exact tensorCasimir_on_inclusion _ ((divergence_homogeneous f hf).C_mul _) i

theorem endComponent_transition_constant (f : I → P) (hf : ∀ i, (f i).IsHomogeneous 2) (i : I) :
    tensorCasimir (Fintype.card I : ℂ) (endComponent f) i + endComponent f i =
      C (Fintype.card I : ℂ) * endComponent f i := by
  rw [endComponent_eigenvalue f hf]
  simp only [map_sub, map_one]
  ring

theorem tensorCasimir_on_divergence_kernel (f : I → P)
    (hf : ∀ i, (f i).IsHomogeneous 2) (hd : ∑ a, pderiv a (f a) = 0) (i : I) :
    tensorCasimir (Fintype.card I : ℂ) f i = C (2 * (Fintype.card I : ℂ)) * f i := by
  rw [tensorCasimir_eq, (hf i).sum_X_mul_pderiv, hd]
  simp only [nsmul_eq_mul, map_mul, map_ofNat, mul_zero, sub_zero]
  ring

theorem endComponent_divergence (f : I → P) (hf : ∀ i, (f i).IsHomogeneous 2) :
    (∑ a, pderiv a (endComponent f a)) = ∑ a, pderiv a (f a) := by
  rw [endComponent_eq f hf,
    tensorInclusion_divergence _ ((divergence_homogeneous f hf).C_mul _),
    ← mul_assoc, ← map_mul, mul_inv_cancel₀ dimension_add_one_ne_zero, map_one, one_mul]

theorem complement_eigenvalue (f : I → P) (hf : ∀ i, (f i).IsHomogeneous 2) (i : I) :
    tensorCasimir (Fintype.card I : ℂ) (f - endComponent f) i =
      C (2 * (Fintype.card I : ℂ)) * (f - endComponent f) i := by
  apply tensorCasimir_on_divergence_kernel
  · intro j
    apply (hf j).sub
    rw [endComponent_eq f hf]
    exact (isHomogeneous_X ℂ j).mul ((divergence_homogeneous f hf).C_mul _)
  · simp only [Pi.sub_apply, map_sub, Finset.sum_sub_distrib, endComponent_divergence f hf, sub_self]

/-- The tensor $e_i^2\otimes e_i^*$ in polynomial coordinates. -/
def activeSquare (i j : I) : P := if j = i then X i ^ 2 else 0

theorem activeSquare_euler (i j : I) :
    (∑ a, X a * pderiv a (activeSquare i j)) = 2 * activeSquare i j := by
  by_cases h : j = i
  · subst j
    simpa [activeSquare, nsmul_eq_mul] using
      (isHomogeneous_X_pow (R := ℂ) i 2).sum_X_mul_pderiv
  · simp [activeSquare, h]

theorem activeSquare_divergence (i : I) :
    (∑ a, pderiv a (activeSquare i a)) = 2 * X i := by
  simp only [activeSquare, apply_ite, map_zero]
  simp

theorem endComponent_on_activeSquare (i j : I) :
    endComponent (activeSquare i) j =
      C (2 / ((Fintype.card I : ℂ) + 1)) * (X j * X i) := by
  rw [endComponent, tensorCasimir_eq, activeSquare_euler, activeSquare_divergence]
  simp only [div_eq_mul_inv, map_mul, map_ofNat]
  ring

/-- The nonzero active coefficient in the proof of Lemma 4.8. -/
theorem active_coefficient (i : I) :
    coeff (Finsupp.single i 2) (endComponent (activeSquare i) i) =
      2 / ((Fintype.card I : ℂ) + 1) := by
  rw [endComponent_on_activeSquare, ← pow_two, coeff_C_mul, coeff_X_pow]
  simp

theorem active_coefficient_ne_zero (i : I) :
    coeff (Finsupp.single i 2) (endComponent (activeSquare i) i) ≠ 0 := by
  rw [active_coefficient]
  exact div_ne_zero two_ne_zero dimension_add_one_ne_zero

end ClassicalFPP.SplitSymplecticEnd
