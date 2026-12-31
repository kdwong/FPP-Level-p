import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneDoubleRotations
import AlgebraicFPP.PlaneCliffordCoordinates

/-! An odd orthogonal representation with spin weights extends to the Clifford algebra. -/
noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 410000
namespace ClassicalFPP.SpinClifford

variable {I X : Type} [AddCommGroup X] [Module ℂ X]


attribute [local instance 100] LieRing.ofAssociativeRing


namespace DoubleRotations

variable {R : I → I → End ℂ X} (h : DoubleRotations R) {a b : I}
  (hab : a ≠ b) (hs : R a b * R a b = -1)

include h hab hs in
theorem pivot_square {i : I} (hi : a ≠ i) : R a i * R a i = -1 := by
  by_cases e : b = i
  · exact e ▸ hs
  exact h.next_square hab hi e hs

include h hab hs in
theorem pivot_mul {i j : I} (hi : a ≠ i) (hj : a ≠ j) (hij : i ≠ j) :
    R a i * R a j = R i j := by
  have hw := h.anti hi hj hij (h.pivot_square hab hs hi)
  have he := h.bracket a i j hi hj hij
  rw [Ring.lie_def,show R a j * R a i = -(R a i * R a j) by rw [hw,neg_neg],sub_neg_eq_add,
    ← two_smul ℂ] at he
  exact smul_right_injective (End ℂ X) (by norm_num : (2 : ℂ) ≠ 0) he

include h hab hs in
theorem volume_axis [Fintype I] (hc : Odd (Fintype.card I)) :
    ∃ z : End ℂ X, z * z = -1 ∧ ∀ i, a ≠ i → z * R a i = -(R a i * z) := by
  let J := {i : I // i ≠ a}
  let _ : LinearOrder J := LinearOrder.lift' (Fintype.equivFin J) (Fintype.equivFin J).injective
  have he : Even (Fintype.card J) := by
    change Even (Fintype.card {i // i ≠ a})
    rw [Fintype.card_subtype_compl (· = a),Fintype.card_subtype_eq]
    obtain ⟨k,hk⟩ := hc
    exact ⟨k,by omega⟩
  obtain ⟨F,hF⟩ := lift_negative_coordinates (fun i : J ↦ R a i.val)
    (fun i ↦ h.pivot_square hab hs i.property.symm)
    (fun i j hij ↦ h.anti i.property.symm j.property.symm
       (Subtype.val_injective.ne hij) (h.pivot_square hab hs i.property.symm))
  refine ⟨Complex.I • volume F,?_,?_⟩
  · rw [smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,volume_square,neg_one_smul]
  intro i hi
  have hk : coordinate F (⟨i, hi.symm⟩ : J) = R a i := hF _
  rw [← hk,smul_mul_assoc,mul_smul_comm,coordinate,volume_multiplication F he,smul_neg]

end DoubleRotations
end ClassicalFPP.SpinClifford
