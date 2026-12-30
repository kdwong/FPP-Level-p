import AlgebraicFPP.CompactPair
import AlgebraicFPP.ImaginaryCompact
import ClassicalFPP.CartanCompactKillingForm
import Mathlib.Tactic.Linarith

/-! Real compact weights and the sign of the dual Killing form. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option maxHeartbeats 520000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactWeightData
variable {K g : Type} [CommRing K] [HopfAlgebra ℝ K] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair K g} (D : CompactWeightData P)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "σ" => complexificationConjugation g
local notation "κ" => killingForm ℂ 𝔤
local notation "W" => Module.Dual ℂ D.h

/-- Real on the imaginary part of the real compact Cartan. -/
def RealOnImaginary (μ : W) : Prop :=
  ∀ T : D.h, ∀ Y : P.kReal, T.val.val = Complex.I ⊗ₜ[ℝ] (Y : g) → (μ T).im = 0

theorem realOnImaginary_add {μ ν : W} (hμ : D.RealOnImaginary μ)
    (hν : D.RealOnImaginary ν) : D.RealOnImaginary (μ+ν) := by
  intro T Y he
  rw [LinearMap.add_apply,Complex.add_im,hμ T Y he,hν T Y he,zero_add]

theorem realOnImaginary_conjugate {μ : W} (hμ : D.RealOnImaginary μ) (H J : D.h)
    (hJ : J.val.val = σ H.val.val) : (μ J).re = -(μ H).re := by
  let T : D.h := Complex.I • (H+J)
  have hj : σ J.val.val = H.val.val := by rw [hJ,complexificationConjugation_involutive]
  have hs : σ T.val.val = -T.val.val := by
    change σ (Complex.I • (H.val.val+J.val.val)) = -(Complex.I • (H.val.val+J.val.val))
    rw [complexificationConjugation_smul,map_add,hj,← hJ,add_comm J.val.val,Complex.conj_I,neg_smul]
  obtain ⟨Y,hY⟩ := imaginary_compact_of_involutions P.theta T.val.val
    (P.complexificationTheta_fixed T.val.property) hs
  have h := hμ T Y hY
  simp only [T,map_smul,map_add,smul_eq_mul,Complex.mul_im,Complex.I_re,Complex.I_im,
    zero_mul,one_mul,zero_add,Complex.add_re] at h
  linarith

/-- On a real weight the minus sign in the Hermitian norm cancels the
conjugation. The scalar is independent of the weight. -/
theorem exists_killing_scale (hD : D.HasKillingNorm) :
    ∃ c : ℝ, 0 < c ∧ ∀ μ : W, D.RealOnImaginary μ → ∃ H : D.h,
      (∀ T : D.h, μ T = κ H.val.val T.val.val) ∧ D.weightForm μ μ = c * (μ H).re := by
  obtain ⟨c,hc,h⟩ := hD.2
  refine ⟨c,hc,fun μ hμ ↦ ?_⟩
  obtain ⟨H,hH,hq⟩ := h μ
  obtain ⟨J,hJ⟩ := hD.1 H
  refine ⟨H,hH,?_⟩
  rw [hq,← hJ,← hH J,D.realOnImaginary_conjugate hμ H J hJ,neg_mul_neg]

end ClassicalFPP.CompactWeightData
