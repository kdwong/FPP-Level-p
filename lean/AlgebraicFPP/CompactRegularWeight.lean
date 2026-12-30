import AlgebraicFPP.CompactFullRho
import AlgebraicFPP.CompactHighestIntegral
import AlgebraicFPP.CompactRealWeights
import ClassicalFPP.CompactCorootPairing

/-! For a compact group the highest weight plus a positive integral
multiple of the half-sum lies in the open positive chamber. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
namespace CompactWeightData

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} (D : CompactWeightData P)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "θ" => complexificationLieEquiv P.theta

variable (hall : P.k = ⊤)

local notation "C" => D.fullOfCompact hall
variable (hD : D.HasKillingNorm)

theorem realOnImaginary_of_coroots (ν : Module.Dual ℂ D.h)
    (hν : ∀ a : (C).h.root, (C).rootBase.IsPos a → (ν (D.coroot (D.compactRoots hall a))).im = 0) :
    D.RealOnImaginary ν := by
  intro T Y hY
  let e := D.compactLift hall
  have hT : complexificationConjugation g T.val.val = -T.val.val := by
    rw [hY,complexificationConjugation_tmul,Complex.conj_I,TensorProduct.neg_tmul]
  have hr := (C).real_of_real_coroots (ν.comp e.symm.toLinearEquiv.toLinearMap)
    (fun b hb ↦ by
      rw [← D.compactRoots_coroot hall b]
      change (ν (e.symm (e _))).im = 0
      rw [LieEquiv.symm_apply_apply]
      exact hν b hb)
    (e T) (fun a ↦ Complex.conj_eq_iff_im.mp (D.imaginary_root_real (D.compactRoots hall a) hT))
  change (ν (e.symm (e T))).im = 0 at hr
  rwa [LieEquiv.symm_apply_apply] at hr

variable {τ : CompactType A} {μ : Module.Dual ℂ D.h}

include hD in
theorem regular_shift_coroot (hμ : D.IsHighestWeight τ μ) (m : ℕ) (hm : 0 < m)
    (a : (C).h.root) (ha : (C).rootBase.IsPos a) :
    ((μ + m • D.rho) (D.coroot (D.compactRoots hall a))).im = 0 ∧
    0 < ((μ + m • D.rho) (D.coroot (D.compactRoots hall a))).re := by
  obtain ⟨k,hk⟩ := hμ.coroot_nat hD (D.compactRoots hall a) ((D.compactRoots_positive hall a).mp ha)
  rw [LinearMap.add_apply,LinearMap.smul_apply,hk,nsmul_eq_mul,Complex.add_im,Complex.add_re,
    Complex.mul_re,Complex.mul_im,D.full_halfSum_real hall a,Complex.natCast_im,
    Complex.natCast_im,Complex.natCast_re,Complex.natCast_re]
  have hp := D.full_halfSum_positive hall a ha
  constructor
  · ring
  · simp only [zero_mul,sub_zero]
    positivity

include hD hall in
theorem regular_shift_real (hμ : D.IsHighestWeight τ μ) (m : ℕ) (hm : 0 < m) :
    D.RealOnImaginary (μ + m • D.rho) :=
  D.realOnImaginary_of_coroots hall _
    (fun a ha ↦ (D.regular_shift_coroot hall hD hμ m hm a ha).1)

include hD in
theorem regular_shift_pairing (hμ : D.IsHighestWeight τ μ) (m : ℕ) (hm : 0 < m)
    (a : (C).h.root) (ha : (C).rootBase.IsPos a) :
    0 < D.weightForm (μ + m • D.rho) (D.compactRoots hall a).val.toLinear := by
  let b := D.compactRoots hall a
  obtain ⟨hi,hp⟩ := D.regular_shift_coroot hall hD hμ m hm a ha
  have ht := D.weightForm_root_eq_coroot (μ + m • D.rho) b hi
  have hb : b.val.toLinear ≠ 0 := by
    intro he
    have hz : b.val (D.coroot b) = 0 := DFunLike.congr_fun he (D.coroot b)
    exact (by norm_num : (2 : ℂ) ≠ 0) ((D.coroot_normalized b).symm.trans hz)
  have hh := ht.trans_gt (mul_pos hp (D.positive _ hb))
  exact pos_of_mul_pos_right hh (by norm_num)

end CompactWeightData
end ClassicalFPP
