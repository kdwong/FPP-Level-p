import AlgebraicFPP.CompactRealWeights
import AlgebraicFPP.DualKillingForm

/-! Restricting the full dual Killing form to the compact Cartan. -/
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

theorem killingRepresentative_compact (C : PositiveCartan 𝔤)
  (ι : D.h →ₗ[ℂ] C.h) (π : C.h →ₗ[ℂ] D.h)
  (hι : ∀ T : D.h, (ι T).val = T.val.val)
  (hπ : ∀ T : C.h, (π T).val.val =
    (1 / 2 : ℂ) • (T.val + P.theta.toLinearMap.baseChange ℂ T.val))
    (μ : W) (H : D.h)
    (h : ∀ T : D.h, μ T = κ H.val.val T.val.val) :
    C.killingRepresentative (μ.comp π) = ι H := by
  apply C.killingRepresentative_unique
  intro T
  have he := killingForm_of_equiv_apply (complexificationLieEquiv P.theta) H.val.val T.val
  rw [P.complexificationTheta_fixed H.val.property] at he
  rw [LinearMap.comp_apply,hι,h,hπ,map_smul,map_add,smul_eq_mul]
  change κ H.val.val T.val = 1 / 2 * (κ H.val.val T.val +
    κ H.val.val (complexificationLieEquiv P.theta T.val))
  rw [he]
  ring

theorem restricted_killing_form (C : PositiveCartan 𝔤)
  (ι : D.h →ₗ[ℂ] C.h) (π : C.h →ₗ[ℂ] D.h)
  (hι : ∀ T : D.h, (ι T).val = T.val.val)
  (hπ : ∀ T : C.h, (π T).val.val =
    (1 / 2 : ℂ) • (T.val + P.theta.toLinearMap.baseChange ℂ T.val))
    (hD : D.HasKillingNorm) :
    ∃ (c : ℝ) (hc : 0 < c), ∀ μ ν : W,
      D.RealOnImaginary μ → D.RealOnImaginary ν →
      D.weightForm μ ν = ((C.scaledKillingForm hc).form (μ.comp π) (ν.comp π)).re := by
  have hleft (H : D.h) : π (ι H) = H := by
    apply Subtype.ext
    apply Subtype.ext
    rw [hπ,hι]
    change (1 / 2 : ℂ) • (H.val.val + complexificationLieEquiv P.theta H.val.val) = H.val.val
    rw [P.complexificationTheta_fixed H.val.property,← two_smul ℂ H.val.val,smul_smul]
    norm_num
  obtain ⟨c,hc,h⟩ := D.exists_killing_scale hD
  let B := C.scaledKillingForm hc
  have hn (μ : W) (hμ : D.RealOnImaginary μ) :
      D.weightForm μ μ = (B.form (μ.comp π) (μ.comp π)).re := by
    obtain ⟨H,hH,hq⟩ := h μ hμ
    change D.weightForm μ μ = ((c : ℂ) * (μ.comp π) (C.killingRepresentative (μ.comp π))).re
    rw [D.killingRepresentative_compact C ι π hι hπ μ H hH,
      LinearMap.comp_apply,hleft,hq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]
  refine ⟨c,hc,fun μ ν hμ hν ↦ ?_⟩
  have hsum := hn (μ + ν) (D.realOnImaginary_add hμ hν)
  have hcomp : (μ + ν).comp π = μ.comp π + ν.comp π := rfl
  rw [hcomp] at hsum
  simp only [map_add,LinearMap.add_apply,Complex.add_re] at hsum
  have hsym : B.form (ν.comp π) (μ.comp π) = B.form (μ.comp π) (ν.comp π) :=
    B.symm.eq (ν.comp π) (μ.comp π)
  rw [D.symmetric.eq ν μ,hsym] at hsum
  change D.weightForm μ ν = (B.form (μ.comp π) (ν.comp π)).re
  linarith only [hsum,hn μ hμ,hn ν hν]

end ClassicalFPP.CompactWeightData
