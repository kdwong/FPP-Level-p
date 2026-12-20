import ClassicalFPP.SectionFiveExchangeSecondYoungFibreSpan
import ClassicalFPP.SectionFiveExchangeSymmetricFibreHom

/-! The actual invariant symmetric Young kernel in the exchange representation. -/

noncomputable section
open MvPolynomial Matrix
open scoped TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing
local notation "Pol" => MvPolynomial ExchangeIndex ℂ
local notation "Vec" => (ExchangeIndex → ℂ)
local notation "Double" => (Pol ⊗[ℂ] Vec) ⊗[ℂ] Vec
local notation "Mat" => Matrix ExchangeIndex ExchangeIndex ℂ
private local instance doubleAddGroup : AddCommGroup Double := TensorProduct.addCommGroup
private local instance doubleModule : Module ℂ Double := TensorProduct.instModule

private def auxiliarySwapEquiv : Double ≃ₗ[ℂ] Double :=
  (TensorProduct.assoc ℂ Pol Vec Vec).trans
    ((TensorProduct.congr (LinearEquiv.refl ℂ Pol) (TensorProduct.comm ℂ Vec Vec)).trans
      (TensorProduct.assoc ℂ Pol Vec Vec).symm)

private theorem auxiliarySwapEquiv_tmul (p : Pol) (u v : Vec) :
    auxiliarySwapEquiv ((p ⊗ₜ[ℂ] u) ⊗ₜ[ℂ] v) = (p ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] u := by
  simp [auxiliarySwapEquiv]

/-- Interchange of the two prescribed auxiliary defining factors. -/
def exchangeAuxiliarySwap : Double →ₗ⁅ℂ,Mat⁆ Double where
  __ := auxiliarySwapEquiv.toLinearMap
  map_lie' := by
    intro M w
    change auxiliarySwapEquiv ⁅M, w⁆ = ⁅M, auxiliarySwapEquiv w⁆
    induction w using TensorProduct.induction_on with
    | zero => simp only [lie_zero, LinearEquiv.map_zero]
    | add z w hz hw => simp only [lie_add, LinearEquiv.map_add, hz, hw]
    | tmul t v =>
      induction t using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.zero_tmul, lie_zero, LinearEquiv.map_zero]
      | add z w hz hw => simp only [TensorProduct.add_tmul, lie_add, LinearEquiv.map_add, hz, hw]
      | tmul p u =>
        simp only [TensorProduct.LieModule.lie_tmul_right, TensorProduct.add_tmul,
          LinearEquiv.map_add, auxiliarySwapEquiv_tmul]
        abel

@[simp] theorem exchangeAuxiliarySwap_tmul (p : Pol) (u v : Vec) :
    exchangeAuxiliarySwap ((p ⊗ₜ[ℂ] u) ⊗ₜ[ℂ] v) = (p ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] u :=
  auxiliarySwapEquiv_tmul p u v

/-- Interchange of auxiliary factors interchanges their original coordinates. -/
theorem exchangeAuxiliarySwap_coordinate (i j : ExchangeIndex) (w : Double) :
    exchangeDoubleCoordinate i j (exchangeAuxiliarySwap w) = exchangeDoubleCoordinate j i w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul t v =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [TensorProduct.add_tmul, map_add, hz, hw]
    | tmul p u => simp only [exchangeAuxiliarySwap_tmul, exchangeDoubleCoordinate_tmul,
        smul_smul, mul_comm]

private local instance degreeInnerAddGroup (d : ℕ) :
    AddCommGroup (exchangePolynomialDegree (J := ExchangeIndex) d ⊗[ℂ] Vec) :=
  TensorProduct.addCommGroup
private local instance degreeDoubleAddGroup (d : ℕ) :
    AddCommGroup ((exchangePolynomialDegree (J := ExchangeIndex) d ⊗[ℂ] Vec) ⊗[ℂ] Vec) :=
  TensorProduct.addCommGroup

/-- The original homogeneous inclusion with both auxiliary factors retained. -/
def exchangeDoubleDegreeInclusion (d : ℕ) :
    (exchangePolynomialDegree (J := ExchangeIndex) d ⊗[ℂ] Vec) ⊗[ℂ] Vec →ₗ⁅ℂ,Mat⁆ Double :=
  TensorProduct.LieModule.map (exchangeDegreeTensorInclusion d) LieModuleHom.id

@[simp] theorem exchangeDoubleDegreeInclusion_tmul (d : ℕ)
    (p : exchangePolynomialDegree (J := ExchangeIndex) d) (u v : Vec) :
    exchangeDoubleDegreeInclusion d ((p ⊗ₜ[ℂ] u) ⊗ₜ[ℂ] v) =
      (p.val ⊗ₜ[ℂ] u) ⊗ₜ[ℂ] v := rfl

theorem exchangeDoubleDegreeInclusion_homogeneous (d : ℕ)
    (z : (exchangePolynomialDegree (J := ExchangeIndex) d ⊗[ℂ] Vec) ⊗[ℂ] Vec)
    (i j : ExchangeIndex) :
    (exchangeDoubleCoordinate i j (exchangeDoubleDegreeInclusion d z)).IsHomogeneous d := by
  induction z using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using isHomogeneous_zero (σ := ExchangeIndex) (R := ℂ) d
  | add z w hz hw => simpa only [map_add] using hz.add hw
  | tmul t v =>
    induction t using TensorProduct.induction_on with
    | zero => simpa only [TensorProduct.zero_tmul, map_zero] using
        isHomogeneous_zero (σ := ExchangeIndex) (R := ℂ) d
    | add z w hz hw => simpa only [TensorProduct.add_tmul, map_add] using hz.add hw
    | tmul p u =>
      simp only [exchangeDoubleDegreeInclusion_tmul, exchangeDoubleCoordinate_tmul]
      simpa only [smul_eq_C_mul] using (p.property.C_mul (u i)).C_mul (v j)

/-- The actual symmetric homogeneous kernel of partial multiplication. -/
def exchangeSecondYoungKernel (n : ℕ) : LieSubmodule ℂ exchangeLie Double :=
  ((exchangeDoubleDegreeInclusion (n + 2)).restrictLie (exchangeSymplecticLie (Fin 2))).range ⊓
    exchangePartialMultiplication.ker ⊓
      (((exchangeAuxiliarySwap.restrictLie (exchangeSymplecticLie (Fin 2))) -
        (LieModuleHom.id : Double →ₗ⁅ℂ,exchangeLie⁆ Double)).ker)

/-- Membership in the invariant kernel supplies the literal coordinate
conditions of the established highest-fibre theorem. -/
theorem exchangeSecondYoungKernel_properties (n : ℕ) (w : exchangeSecondYoungKernel n) :
    (∀ i j, (exchangeDoubleCoordinate i j w.val).IsHomogeneous (n + 2)) ∧
    exchangePartialMultiplication w.val = 0 ∧
    (∀ i j, exchangeDoubleCoordinate i j w.val = exchangeDoubleCoordinate j i w.val) := by
  have h := w.property
  change (w.val ∈ ((exchangeDoubleDegreeInclusion (n + 2)).restrictLie
      (exchangeSymplecticLie (Fin 2))).range ∧ exchangePartialMultiplication w.val = 0) ∧
    (exchangeAuxiliarySwap w.val - w.val = 0) at h
  obtain ⟨z, hz⟩ := h.1.1
  have hhom (i j : ExchangeIndex) :
      (exchangeDoubleCoordinate i j w.val).IsHomogeneous (n + 2) := by
    rw [← hz]
    exact exchangeDoubleDegreeInclusion_homogeneous (n + 2) z i j
  refine ⟨hhom, h.1.2, ?_⟩
  have hswap : exchangeAuxiliarySwap w.val = w.val := sub_eq_zero.mp h.2
  intro i j
  exact (congrArg (exchangeDoubleCoordinate i j) hswap).symm.trans
    (exchangeAuxiliarySwap_coordinate i j w.val)

/-- The actual invariant kernel has no vector in the independent-plane
highest fibre of weight (0,n+2). -/
theorem exchangeSecondYoungKernel_highest_eq_zero (n : ℕ) (w : exchangeSecondYoungKernel n)
    (hH₀ : ⁅exchangeH 0 1, w.val⁆ = 0)
    (hH₁ : ⁅exchangeH 1 0, w.val⁆ = ((n : ℂ) + 2) • w.val)
    (hE₀ : ⁅exchangeE 1, w.val⁆ = 0)
    (hE₁ : ⁅exchangeE 3, w.val⁆ = 0) : w = 0 := by
  obtain ⟨hhom, hm, hsym⟩ := exchangeSecondYoungKernel_properties n w
  apply Subtype.ext
  exact exchangeSecondYoung_symmetric_highest_kernel_eq_zero n w.val hhom
    hH₀ hH₁ hsym hE₀ hE₁ hm

end ClassicalFPP.SectionFive
