import ClassicalFPP.HermitianPolynomialSpecialization
import Mathlib.LinearAlgebra.Matrix.Adjugate

noncomputable section

open Polynomial Matrix

namespace ClassicalFPP

section Cycles

variable {K m n r : Type*} [Field K] [Fintype m] [Fintype n] [Fintype r] [DecidableEq r]

private abbrev evalVector {i : Type*} (t : K) (v : i → K[X]) : i → K :=
  (evalRingHom t) ∘ v

private theorem evalVector_mulVec {i j : Type*} [Fintype j] (t : K)
    (M : Matrix i j K[X]) (v : j → K[X]) :
    evalVector t (M *ᵥ v) = M.map (evalRingHom t) *ᵥ evalVector t v :=
  funext (RingHom.map_mulVec (evalRingHom t) M v)

/-- A cycle at the special parameter lifts polynomially if a square minor is invertible
at that parameter. At a parameter where the chosen projection is injective on the
image of the differential, the lifted vector is again a cycle. -/
theorem exists_polynomial_cycle_of_minor
    (M : Matrix m n K[X]) (P : Matrix n r K[X]) (Q : Matrix r m K[X])
    (hminor : ((Q * M * P).det).eval 0 ≠ 0)
    (v : n → K) (hv : M.map (evalRingHom 0) *ᵥ v = 0) :
    ∃ w : n → K[X], (fun j ↦ (w j).eval 0) = v ∧
      ∀ t : K, (∀ x : n → K, Q.map (evalRingHom t) *ᵥ (M.map (evalRingHom t) *ᵥ x) = 0 →
        M.map (evalRingHom t) *ᵥ x = 0) →
        M.map (evalRingHom t) *ᵥ (fun j ↦ (w j).eval t) = 0 := by
  let B := Q * M * P
  let δ := B.det
  let vC : n → K[X] := fun j ↦ C (v j)
  let w := C (δ.eval 0)⁻¹ • (δ • vC - P *ᵥ B.cramer ((Q * M) *ᵥ vC))
  have hw : (Q * M) *ᵥ w = 0 := by
    change (Q * M) *ᵥ (C (δ.eval 0)⁻¹ •
      (δ • vC - P *ᵥ B.cramer ((Q * M) *ᵥ vC))) = 0
    rw [mulVec_smul, mulVec_sub, mulVec_smul, mulVec_mulVec]
    change C (δ.eval 0)⁻¹ • (δ • ((Q * M) *ᵥ vC) - B *ᵥ B.cramer ((Q * M) *ᵥ vC)) = 0
    rw [mulVec_cramer, sub_self, smul_zero]
  have hev (t : K) : evalVector t vC = v := by
    funext j
    exact eval_C
  have hv₀ : evalVector 0 ((Q * M) *ᵥ vC) = 0 := by
    rw [← mulVec_mulVec, evalVector_mulVec, evalVector_mulVec, hev 0, hv, mulVec_zero]
  have hcr : evalVector 0 (B.cramer ((Q * M) *ᵥ vC)) = 0 := by
    rw [cramer_eq_adjugate_mulVec, evalVector_mulVec, hv₀, mulVec_zero]
  have hc : evalVector 0 (P *ᵥ B.cramer ((Q * M) *ᵥ vC)) = 0 := by
    rw [evalVector_mulVec, hcr, mulVec_zero]
  refine ⟨w, ?_, fun t hinj ↦ hinj _ ?_⟩
  · funext j
    have hj : ((P *ᵥ B.cramer ((Q * M) *ᵥ vC)) j).eval 0 = 0 :=
      congrFun hc j
    change ((C (δ.eval 0)⁻¹) * (δ * C (v j) - (P *ᵥ B.cramer ((Q * M) *ᵥ vC)) j)).eval 0 = v j
    rw [eval_mul, eval_C, eval_sub, eval_mul, eval_C, hj, sub_zero, ← mul_assoc,
      inv_mul_cancel₀ hminor, one_mul]
  · have h := congrArg (evalVector t) hw
    have hz : evalVector t (0 : r → K[X]) = 0 := funext fun _ ↦ map_zero _
    rw [← mulVec_mulVec, evalVector_mulVec, evalVector_mulVec, hz] at h
    exact h

end Cycles

variable {m n r : Type*} [Fintype m] [Fintype n] [Fintype r] [DecidableEq r]

/-- Nonnegativity of the polynomial pairing on cycles at arbitrarily small positive
parameters specializes to nonnegativity on every cycle at zero, under the minor criterion. -/
theorem polynomial_cycle_pairing_nonnegative_at_zero
    (M : Matrix m n ℝ[X]) (P : Matrix n r ℝ[X]) (Q : Matrix r m ℝ[X])
    (B : Matrix n n ℝ[X]) (hminor : ((Q * M * P).det).eval 0 ≠ 0)
    (h : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ t < ε ∧
      (∀ x : n → ℝ, Q.map (evalRingHom t) *ᵥ (M.map (evalRingHom t) *ᵥ x) = 0 →
        M.map (evalRingHom t) *ᵥ x = 0) ∧
      (∀ x : n → ℝ, M.map (evalRingHom t) *ᵥ x = 0 →
        0 ≤ x ⬝ᵥ (B.map (evalRingHom t) *ᵥ x)))
    (v : n → ℝ) (hv : M.map (evalRingHom 0) *ᵥ v = 0) :
    0 ≤ v ⬝ᵥ (B.map (evalRingHom 0) *ᵥ v) := by
  obtain ⟨w, h₀, hw⟩ := exists_polynomial_cycle_of_minor M P Q hminor v hv
  let p := w ⬝ᵥ (B *ᵥ w)
  have hp (t : ℝ) :
      p.eval t = evalVector t w ⬝ᵥ (B.map (evalRingHom t) *ᵥ evalVector t w) := by
    change evalRingHom t (w ⬝ᵥ (B *ᵥ w)) = _
    rw [RingHom.map_dotProduct]
    change evalVector t w ⬝ᵥ evalVector t (B *ᵥ w) = _
    rw [evalVector_mulVec]
  have hv₀ : evalVector 0 w = v := h₀
  rw [← hv₀, ← hp 0]
  apply polynomial_eval_zero_nonnegative
  intro ε hε
  obtain ⟨t, htp, hte, hinj, hpos⟩ := h ε hε
  exact ⟨t, htp, hte, (hp t).symm ▸ hpos _ (hw t hinj)⟩

end ClassicalFPP

