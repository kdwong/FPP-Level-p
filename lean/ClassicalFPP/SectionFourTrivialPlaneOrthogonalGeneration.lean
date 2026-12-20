import ClassicalFPP.SectionFourPlaneHighestWeight
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

noncomputable section

open Matrix
open scoped Matrix

set_option autoImplicit false

namespace ClassicalFPP.SectionFour.RealPlane

local notation "M" => Matrix (Fin 3) (Fin 3) ℂ

/-- Rotations in the three coordinate planes, in the convention that
the upper off-diagonal entry is the second parameter. -/
def planeRotation01 (a b : ℂ) : M := !![a,b,0; -b,a,0; 0,0,1]
def planeRotation02 (a b : ℂ) : M := !![a,0,b; 0,1,0; -b,0,a]
def planeRotation12 (a b : ℂ) : M := !![1,0,0; 0,a,b; 0,-b,a]

private theorem planeRotation01_orthogonal (a b : ℂ) (h : a ^ 2 + b ^ 2 = 1) :
    (planeRotation01 a b).transpose * planeRotation01 a b = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeRotation01, Matrix.mul_apply, Fin.sum_univ_three, pow_two] at h ⊢ <;>
    first | exact h | (simpa [add_comm, pow_two] using h) | ring

private theorem planeRotation02_orthogonal (a b : ℂ) (h : a ^ 2 + b ^ 2 = 1) :
    (planeRotation02 a b).transpose * planeRotation02 a b = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeRotation02, Matrix.mul_apply, Fin.sum_univ_three, pow_two] at h ⊢ <;>
    first | exact h | (simpa [add_comm, pow_two] using h) | ring

private theorem planeRotation01_det (a b : ℂ) :
    (planeRotation01 a b).det = a ^ 2 + b ^ 2 := by
  simp [planeRotation01, Matrix.det_fin_three, pow_two]

private theorem planeRotation02_det (a b : ℂ) :
    (planeRotation02 a b).det = a ^ 2 + b ^ 2 := by
  simp [planeRotation02, Matrix.det_fin_three, pow_two]

private theorem planeRotation01_transpose (a b : ℂ) :
    (planeRotation01 a b).transpose = planeRotation01 a (-b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planeRotation01]

private theorem planeRotation02_transpose (a b : ℂ) :
    (planeRotation02 a b).transpose = planeRotation02 a (-b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planeRotation02]

private theorem planeRotation_fixed_first (g : M)
    (ho : g.transpose * g = 1) (hd : g.det = 1)
    (h0 : g 0 0 = 1) (h1 : g 1 0 = 0) (h2 : g 2 0 = 0) :
    ∃ a b : ℂ, a ^ 2 + b ^ 2 = 1 ∧ g = planeRotation12 a b := by
  have hrow (i : Fin 3) (hi : i ≠ 0) : g 0 i = 0 := by
    have h := congrFun (congrFun ho 0) i
    simpa [Matrix.mul_apply, Fin.sum_univ_three, h0, h1, h2, Matrix.one_apply, hi.symm] using h
  have h01 := hrow 1 (by decide)
  have h02 := hrow 2 (by decide)
  let a := g 1 1
  let b := g 1 2
  let c := g 2 1
  let d := g 2 2
  have hab : a * d - b * c = 1 := by
    simpa [Matrix.det_fin_three, h0, h1, h2, h01, h02, a, b, c, d] using hd
  have ha : a * a + c * c = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three, h01, a, c] using congrFun (congrFun ho 1) 1
  have hb : b * b + d * d = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three, h02, b, d] using congrFun (congrFun ho 2) 2
  have hc : a * b + c * d = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three, h01, h02, a, b, c, d] using
      congrFun (congrFun ho 1) 2
  have hda : d = a := by linear_combination a * hab + c * hc - d * ha
  have hcb : c = -b := by linear_combination d * hc - c * hb - b * hab
  refine ⟨a,b,?_,?_⟩
  · rw [hcb] at ha
    linear_combination ha
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [planeRotation12, h0, h1, h2, h01, h02, a, b] <;> first | exact hcb | exact hda

private theorem planeRotation_eliminate (g : M)
    (ho : g.transpose * g = 1) (hd : g.det = 1)
    (h : g 0 0 ^ 2 + g 1 0 ^ 2 ≠ 0) :
    ∃ a b r x c d : ℂ,
      a ^ 2 + b ^ 2 = 1 ∧ r ^ 2 + x ^ 2 = 1 ∧ c ^ 2 + d ^ 2 = 1 ∧
      g = planeRotation01 a b * (planeRotation02 r x * planeRotation12 c d) := by
  let u := g 0 0
  let v := g 1 0
  let w := g 2 0
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (u ^ 2 + v ^ 2) (by decide : 0 < (2 : ℕ))
  have hr₀ : r ≠ 0 := fun he ↦ h (by simpa [he] using hr.symm)
  have hnorm : u ^ 2 + v ^ 2 + w ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three, u, v, w, pow_two] using congrFun (congrFun ho 0) 0
  let a := u / r
  let b := v / r
  have ha : a ^ 2 + b ^ 2 = 1 := by
    dsimp only [a,b]
    rw [div_pow, div_pow, ← add_div, ← hr, div_self (pow_ne_zero _ hr₀)]
  have hc : r ^ 2 + w ^ 2 = 1 := by rw [hr]; exact hnorm
  let P := planeRotation01 a b
  let Q := planeRotation02 r w
  let A := Q * (P * g)
  have hP : P.transpose * P = 1 := planeRotation01_orthogonal a b ha
  have hQ : Q.transpose * Q = 1 := planeRotation02_orthogonal r w hc
  have hA : A.transpose * A = 1 := by
    simp only [A, Matrix.transpose_mul]
    calc
      (g.transpose * P.transpose) * Q.transpose * (Q * (P * g)) =
          g.transpose * (P.transpose * ((Q.transpose * Q) * (P * g))) := by noncomm_ring
      _ = g.transpose * ((P.transpose * P) * g) := by rw [hQ, one_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hP, one_mul, ho]
  have hAd : A.det = 1 := by
    simp [A, P, Q, Matrix.det_mul, planeRotation01_det, planeRotation02_det, ha, hc, hd]
  have hP0 : (P * g) 0 0 = r := by
    have he : a * u + b * v = r := by
      dsimp only [a,b]
      field_simp
      linear_combination -hr
    simpa [P, planeRotation01, Matrix.mul_apply, Fin.sum_univ_three, u, v] using he
  have hP1 : (P * g) 1 0 = 0 := by
    simp [P, planeRotation01, Matrix.mul_apply, Fin.sum_univ_three, a, b, u, v]
    ring
  have hP2 : (P * g) 2 0 = w := by
    simp [P, planeRotation01, Matrix.mul_apply, Fin.sum_univ_three, w]
  have hAcolumn (i : Fin 3) : A i 0 = Q i 0 * r + Q i 1 * 0 + Q i 2 * w := by
    change (Q * (P * g)) i 0 = _
    rw [Matrix.mul_apply, Fin.sum_univ_three, hP0, hP1, hP2]
  have hA0 : A 0 0 = 1 := by
    rw [hAcolumn]
    change r * r + (0 : ℂ) * 0 + w * w = 1
    simpa [pow_two] using hc
  have hA1 : A 1 0 = 0 := by
    rw [hAcolumn]
    change (0 : ℂ) * r + 1 * 0 + 0 * w = 0
    simp
  have hA2 : A 2 0 = 0 := by
    rw [hAcolumn]
    change -w * r + (0 : ℂ) * 0 + r * w = 0
    ring
  obtain ⟨c,d,hcd,hA'⟩ := planeRotation_fixed_first A hA hAd hA0 hA1 hA2
  refine ⟨a,-b,r,-w,c,d,by simpa using ha,by simpa using hc,hcd,?_⟩
  rw [← planeRotation01_transpose, ← planeRotation02_transpose, ← hA']
  change g = P.transpose * (Q.transpose * (Q * (P * g)))
  rw [← Matrix.mul_assoc Q.transpose Q, hQ, one_mul, ← Matrix.mul_assoc, hP, one_mul]

/-- Every complex special orthogonal matrix in dimension three lies
in the submonoid generated by the three algebraic plane circles. -/
theorem planeSpecialOrthogonal_mem_closure (S : Submonoid M)
    (h01 : ∀ a b : ℂ, a ^ 2 + b ^ 2 = 1 → planeRotation01 a b ∈ S)
    (h02 : ∀ a b : ℂ, a ^ 2 + b ^ 2 = 1 → planeRotation02 a b ∈ S)
    (h12 : ∀ a b : ℂ, a ^ 2 + b ^ 2 = 1 → planeRotation12 a b ∈ S)
    (g : M) (ho : g.transpose * g = 1) (hd : g.det = 1) : g ∈ S := by
  have helim (g : M) (ho : g.transpose * g = 1) (hd : g.det = 1)
      (h : g 0 0 ^ 2 + g 1 0 ^ 2 ≠ 0) : g ∈ S := by
    obtain ⟨a,b,r,x,c,d,ha,hr,hc,hg⟩ := planeRotation_eliminate g ho hd h
    rw [hg]
    exact S.mul_mem (h01 _ _ ha) (S.mul_mem (h02 _ _ hr) (h12 _ _ hc))
  by_cases h : g 0 0 ^ 2 + g 1 0 ^ 2 = 0
  · let P := planeRotation02 0 1
    have hP : P.transpose * P = 1 := planeRotation02_orthogonal 0 1 (by norm_num)
    have hnorm : g 0 0 ^ 2 + g 1 0 ^ 2 + g 2 0 ^ 2 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_three, pow_two] using congrFun (congrFun ho 0) 0
    have hfirst : (P * g) 0 0 = g 2 0 := by
      simp [P, planeRotation02, Matrix.mul_apply, Fin.sum_univ_three]
    have hsecond : (P * g) 1 0 = g 1 0 := by
      simp [P, planeRotation02, Matrix.mul_apply, Fin.sum_univ_three]
    by_cases h' : g 2 0 ^ 2 + g 1 0 ^ 2 = 0
    · let Q := planeRotation12 0 1
      have hQ : Q.transpose * Q = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> norm_num [Q, planeRotation12, Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two]
      have hQd : Q.det = 1 := by norm_num [Q, planeRotation12, Matrix.det_fin_three, Matrix.cons_val_two]
      have hnorm' : g 0 0 ^ 2 + g 2 0 ^ 2 ≠ 0 := by
        intro hh
        have htwo : (2 : ℂ) = 0 := by linear_combination h + h' + hh - 2 * hnorm
        norm_num at htwo
      have hg0 : (Q * g) 0 0 = g 0 0 := by
        simp [Q, planeRotation12, Matrix.mul_apply, Fin.sum_univ_three]
      have hg1 : (Q * g) 1 0 = g 2 0 := by
        simp [Q, planeRotation12, Matrix.mul_apply, Fin.sum_univ_three]
      have hmem := helim (Q * g)
        (by rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q.transpose Q, hQ, one_mul, ho])
        (by rw [Matrix.det_mul, hQd, hd, one_mul]) (by rwa [hg0,hg1])
      have hQt : Q.transpose ∈ S := by
        have he : Q.transpose = planeRotation12 0 (-1) := by
          ext i j
          fin_cases i <;> fin_cases j <;> norm_num [Q, planeRotation12]
        rw [he]
        exact h12 _ _ (by norm_num)
      simpa only [← Matrix.mul_assoc, hQ, one_mul] using S.mul_mem hQt hmem
    · have hmem := helim (P * g)
        (by rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P.transpose P, hP, one_mul, ho])
        (by simp [Matrix.det_mul, P, planeRotation02_det, hd])
        (by rwa [hfirst,hsecond])
      have hPt : P.transpose ∈ S := by
        change (planeRotation02 0 1).transpose ∈ S
        rw [planeRotation02_transpose]
        exact h02 _ _ (by norm_num)
      simpa only [← Matrix.mul_assoc, hP, one_mul] using S.mul_mem hPt hmem
  · exact helim g ho hd h

/-- The three circles together with the scalar matrix `-1` generate
the full complex orthogonal matrix group. -/
theorem planeOrthogonal_mem_closure (S : Submonoid M)
    (h01 : ∀ a b : ℂ, a ^ 2 + b ^ 2 = 1 → planeRotation01 a b ∈ S)
    (h02 : ∀ a b : ℂ, a ^ 2 + b ^ 2 = 1 → planeRotation02 a b ∈ S)
    (h12 : ∀ a b : ℂ, a ^ 2 + b ^ 2 = 1 → planeRotation12 a b ∈ S)
    (hscalar : -(1 : M) ∈ S) (g : M) (ho : g.transpose * g = 1) : g ∈ S := by
  have hd : g.det * g.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using congrArg Matrix.det ho
  have he : (g.det - 1) * (g.det + 1) = 0 := by linear_combination hd
  rcases mul_eq_zero.mp he with h | h
  · exact planeSpecialOrthogonal_mem_closure S h01 h02 h12 g ho (sub_eq_zero.mp h)
  · have hdet : (-g).det = 1 := by
      rw [Matrix.det_neg, Fintype.card_fin, show g.det = -1 by linear_combination h]
      norm_num
    have hg : -g ∈ S := planeSpecialOrthogonal_mem_closure S h01 h02 h12 (-g)
      (by simpa only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg] using ho) hdet
    simpa only [Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul, neg_neg] using S.mul_mem hscalar hg

end ClassicalFPP.SectionFour.RealPlane
