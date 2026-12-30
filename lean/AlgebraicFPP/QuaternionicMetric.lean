import AlgebraicFPP.QuaternionicCompactRho
import ClassicalFPP.CompactCorootPairing
import AlgebraicFPP.CompactRealWeights
import AlgebraicFPP.CompactCartanRoots

/-! Coordinate form of the invariant norm for the quaternionic Cartan. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeC
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
open ClassicalFPP.SectionSeven ClassicalFPP.SectionEight Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}
local notation "J" => Fin n ⊕ Fin n

namespace Matrices
variable (C : Matrices D n)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
local notation "θ" => complexificationLieEquiv P.theta
local notation "B₀" => D.weightForm

/-- Pairing with a coordinate axis reads off the corresponding coefficient,
up to the squared length of the axis. -/
theorem axis_pair (v : Fin n → ℝ) (i : Fin n) :
    B₀ (weight C.q v) (C.x i) = v i * B₀ (C.x i) (C.x i) := by
  obtain ⟨a,_,ha⟩ := C.long_root i
  have hc := C.long_coroot_eq i a ha
  have he : a.val.toLinear = C.x i + C.x i := ha.trans (map_add _ _ _)
  have hn : weight C.q v (D.coroot a) = (v i : ℂ) := by rw [hc,C.weight_axes]
  have h := D.weightForm_root_eq_coroot (weight C.q v) a (by rw [hn,Complex.ofReal_im])
  rw [hn,Complex.ofReal_re,he] at h
  simp only [map_add,LinearMap.add_apply] at h
  linarith

theorem axis_pos (i : Fin n) : 0 < B₀ (C.x i) (C.x i) := by
  apply D.positive
  intro he
  have h : C.x i (C.axes i) = 1 := by
    rw [x,C.axis_eval,C.axes_apply,if_pos rfl]
  rw [he,LinearMap.zero_apply] at h
  exact zero_ne_one h

private theorem axis_eq_of_lt {i j : Fin n} (h : i < j) :
    B₀ (C.x i) (C.x i) = B₀ (C.x j) (C.x j) := by
  obtain ⟨a,_,ha⟩ := C.difference_root h
  have hc := C.difference_coroot_eq h a ha
  have he : a.val.toLinear = C.x i - C.x j := ha.trans (map_sub _ _ _)
  have hi : C.x i (D.coroot a) = 1 := by
    rw [hc,map_sub,x,C.axis_eval,C.axis_eval,C.axes_apply,C.axes_apply,if_pos rfl,
      if_neg h.ne.symm,sub_zero]
  have hr := D.reflection_invariant a (C.x i) (C.x i)
  rw [hi,one_smul,he,sub_sub_cancel] at hr
  exact hr.symm

theorem axes_eq (i j : Fin n) :
    B₀ (C.x i) (C.x i) = B₀ (C.x j) (C.x j) := by
  rcases lt_trichotomy i j with h|rfl|h
  · exact C.axis_eq_of_lt h
  · rfl
  · exact (C.axis_eq_of_lt h).symm

theorem coordinate_reality (hD : D.HasKillingNorm) (i : Fin n) :
    D.RealOnImaginary (C.x i) := by
  intro T Y hY
  have ht : complexificationConjugation g₀ T.val.val = -T.val.val := by
    rw [hY,complexificationConjugation_tmul,Complex.conj_I,TensorProduct.neg_tmul]
  obtain ⟨a,_,ha⟩ := C.long_root i
  have h := Complex.conj_eq_iff_im.mp (D.imaginary_root_real a ht)
  have he : a.val.toLinear = C.x i + C.x i := ha.trans (map_add _ _ _)
  change ((a.val.toLinear : Module.Dual ℂ D.h) T).im = 0 at h
  rw [he,LinearMap.add_apply,Complex.add_im] at h
  linarith

theorem real_weight (hD : D.HasKillingNorm) (v : Fin n → ℝ) :
    D.RealOnImaginary (weight C.q v) := by
  intro T Y hY
  rw [weight_eval,Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi := C.coordinate_reality hD i T Y hY
  rw [x,C.axis_eval] at hi
  rw [Complex.mul_im,Complex.ofReal_im,hi,zero_mul,mul_zero,add_zero]

end Matrices
end TypeC
end ClassicalFPP.SectionNine
