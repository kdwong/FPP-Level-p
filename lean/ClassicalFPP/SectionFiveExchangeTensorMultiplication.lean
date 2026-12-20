import ClassicalFPP.SectionFiveExchangeCrossCasimir
import ClassicalFPP.SectionFiveExchangeDegree

/-! Multiplication of polynomial tensors and its homogeneous degrees. -/

noncomputable section
open MvPolynomial
open scoped TensorProduct Matrix

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

local notation "P" => MvPolynomial ExchangeIndex ℂ
local notation "V" => ExchangeIndex → ℂ
local notation "Mat" => exchangeMatrix (Fin 2)

def exchangeTensorMultiplication : P →ₗ[ℂ] Module.End ℂ (P ⊗[ℂ] V) where
  toFun p := TensorProduct.map ((LinearMap.mul ℂ P) p) LinearMap.id
  map_add' p q := by
    apply TensorProduct.ext
    ext f v
    simp [TensorProduct.add_tmul]
  map_smul' c p := by
    apply TensorProduct.ext
    ext f v
    simp [← TensorProduct.smul_tmul']

@[simp] theorem exchangeTensorMultiplication_tmul (p f : P) (v : V) :
    exchangeTensorMultiplication p (f ⊗ₜ[ℂ] v) = (p * f) ⊗ₜ[ℂ] v := rfl

theorem exchangeTensorMultiplication_equivariant (M : Mat) (p : P) (t : P ⊗[ℂ] V) :
    ⁅M, exchangeTensorMultiplication p t⁆ =
      exchangeTensorMultiplication (SplitSymplecticEnd.definingDerivation M p) t +
        exchangeTensorMultiplication p ⁅M, t⁆ := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [lie_add, map_add, hx, hy]; abel
  | tmul f v =>
    simp only [TensorProduct.LieModule.lie_tmul_right, map_add, exchangeTensorMultiplication_tmul]
    change (SplitSymplecticEnd.definingDerivation M (p * f) ⊗ₜ[ℂ] v) +
        ((p * f) ⊗ₜ[ℂ] (M *ᵥ v)) =
      ((SplitSymplecticEnd.definingDerivation M p * f) ⊗ₜ[ℂ] v) +
        (((p * SplitSymplecticEnd.definingDerivation M f) ⊗ₜ[ℂ] v) + ((p * f) ⊗ₜ[ℂ] (M *ᵥ v)))
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    rw [mul_comm f (SplitSymplecticEnd.definingDerivation M p), TensorProduct.add_tmul]
    abel

theorem exchangeTensorMultiplication_symmetrization (p : P) (t : P ⊗[ℂ] V) :
    exchangeSymmetrization (exchangeTensorMultiplication p t) = p * exchangeSymmetrization t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, mul_add]
  | tmul f v => simp [mul_assoc]

theorem exchangeTensorMultiplication_degree {d r : ℕ} (p : P) (hp : p.IsHomogeneous d)
    (t : exchangePolynomialDegree (J := ExchangeIndex) r ⊗[ℂ] V) :
    ∃ u : exchangePolynomialDegree (J := ExchangeIndex) (d + r) ⊗[ℂ] V,
      exchangeDegreeTensorInclusion (d + r) u =
        exchangeTensorMultiplication p (exchangeDegreeTensorInclusion r t) := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    exact ⟨u + v, by simp only [map_add, hu, hv]⟩
  | tmul f v => exact ⟨(⟨p * f.val, hp.mul f.property⟩ ⊗ₜ[ℂ] v), rfl⟩

end ClassicalFPP.SectionFive
