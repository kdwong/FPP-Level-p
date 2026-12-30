import ClassicalFPP.SphericalMomentsProjection
import Mathlib.Tactic.NoncommRing

/-! Upper triangularity expressed in the adjoint representation. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP.SphericalMoments

open Matrix
variable {T : Type*} [Fintype T] [DecidableEq T]
local notation "Mat" => Matrix T T ℂ
local notation "Big" => Matrix (T ⊕ T) (T ⊕ T) ℂ

private theorem double_cancel {U V : Big} (h : U+U = V+V) : U = V := by
  ext i j
  have e := congrArg (fun W : Big ↦ W i j) h
  simp only [Matrix.add_apply] at e
  exact mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) (by rw [two_mul,two_mul,e])

/-- An involution gives the projection onto its positive eigenspace. -/
theorem projector_of_involution {P X : Big}
    (h : X = P + P - 1) (hx : X * X = 1) : P * P = P := by
  apply double_cancel
  apply double_cancel
  rw [h] at hx
  calc
    _ = (P + P - 1) * (P + P - 1) - 1 + ((P+P)+(P+P)) := by noncomm_ring
    _ = _ := by rw [hx,sub_self,zero_add]

/-- The vanishing of the negative adjoint component suffices to
preserve the image of the projection. This criterion uses only
the adjoint action of the group. -/
theorem projector_of_grading {P X : Big} (Y : Big)
    (hp : P * P = P) (h : X = P+P-1)
    (hy : X * (X*Y-Y*X) - (X*Y-Y*X) * X = (X*Y-Y*X) + (X*Y-Y*X)) :
    P * (Y * P) = Y * P := by
  let V := P*Y-Y*P
  have e (U : Big) : X*U-U*X = (P*U-U*P) + (P*U-U*P) := by rw [h]; noncomm_ring
  have hv : P*V-V*P = V := by
    apply double_cancel
    apply double_cancel
    calc
      _ = X * (X*Y-Y*X) - (X*Y-Y*X) * X := by
        rw [e Y,e]
        unfold V
        noncomm_ring
      _ = _ := by rw [hy,e Y]
  unfold V at hv
  rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc P P,hp,Matrix.mul_assoc Y P,
    hp,Matrix.mul_assoc P Y P] at hv
  apply double_cancel
  calc
    _ = (P*Y-Y*P) - (P*Y-P*(Y*P) - (P*(Y*P)-Y*P)) + (Y*P+Y*P) := by abel
    _ = _ := by rw [hv,sub_self,zero_add]

end ClassicalFPP.SphericalMoments
