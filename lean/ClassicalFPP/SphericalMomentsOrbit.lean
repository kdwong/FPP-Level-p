import ClassicalFPP.SphericalMomentsCoordinates
import ClassicalFPP.SphericalMomentsGrading

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP.SphericalMoments

open Matrix
variable {T : Type*} [Fintype T] [DecidableEq T]
local notation "Mat" => Matrix T T ℂ
local notation "Big" => Matrix (T ⊕ T) (T ⊕ T) ℂ

variable [Nonempty T]

private theorem twice_half (A : Mat) :
    (2 : ℂ)⁻¹ • A + (2 : ℂ)⁻¹ • A = A := by
  rw [← add_smul, show (2 : ℂ)⁻¹ + 2⁻¹ = 1 by norm_num,one_smul]

/-- On the orbit of the grading element, the first spectral projector
has two scalar diagonal blocks. -/
theorem polar_projector (X : Big)
    (h₁ : X.toBlocks₁₁ = height X • (1 : Mat))
    (h₂ : X.toBlocks₂₂ = -height X • (1 : Mat)) :
    let P := polarProjection ((1-height X)/2)
      ((2 : ℂ)⁻¹ • X.toBlocks₁₂) ((2 : ℂ)⁻¹ • X.toBlocks₂₁)
    X = P + P - 1 := by
  dsimp only [polarProjection]
  rw [sub_eq_add_neg,← Matrix.fromBlocks_one (l := T) (m := T),
    Matrix.fromBlocks_neg,Matrix.fromBlocks_add,Matrix.fromBlocks_add,
    twice_half,twice_half,neg_zero,add_zero,add_zero]
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks X]
  rw [h₁,h₂]
  have hsub (z : ℂ) : z • (1 : Mat) - 1 = (z-1) • (1 : Mat) := by rw [sub_smul,one_smul]
  congr 1
  · rw [← add_smul,← sub_eq_add_neg,hsub]
    congr 1
    ring
  · rw [← add_smul,← sub_eq_add_neg,hsub]
    congr 1
    ring

/-- The logarithmic derivative is obtained using the adjoint action
and the invariant trace pairing, even for a covering group. -/
theorem orbit_log_derivative {ι : Type*} [Fintype ι]
    (E : ι → Mat) (X Y : Big) (a : ℂ)
    (hb : ∑ i, transverse (E i) X • E i = X.toBlocks₁₂)
    (h₁ : X.toBlocks₁₁ = height X • (1 : Mat))
    (h₂ : X.toBlocks₂₂ = -height X • (1 : Mat)) (hx : X * X = 1)
    (hy : X * (X*Y-Y*X) - (X*Y-Y*X) * X = (X*Y-Y*X) + (X*Y-Y*X))
    (ht : Matrix.trace (Y*X) + Matrix.trace Y = 2 * (Fintype.card T : ℂ) * a) :
    (∑ i, lower (E i) Y * (-transverse (E i) X)) = (1-height X) *
      (2 * (a - Matrix.trace Y.toBlocks₂₂ / (Fintype.card T : ℂ))) := by
  let P := polarProjection ((1-height X)/2)
      ((2 : ℂ)⁻¹ • X.toBlocks₁₂) ((2 : ℂ)⁻¹ • X.toBlocks₂₁)
  have hP : X = P+P-1 := polar_projector X h₁ h₂
  have hp := projector_of_involution hP hx
  have he := projector_of_grading Y hp hP hy
  have et : Matrix.trace (Y * P) = (Fintype.card T : ℂ) * a := by
    rw [hP,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_one,
      Matrix.trace_sub,Matrix.trace_add] at ht
    linear_combination ht / 2
  have hb' := hb.trans (twice_half _).symm
  have h := log_derivative E (fun i ↦ transverse (E i) X) Y hp he hb'
  rw [← show (1-height X) = 2*((1-height X)/2) by ring, et] at h
  rw [h]
  have hn : (Fintype.card T : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := T)
  field_simp

end ClassicalFPP.SphericalMoments
