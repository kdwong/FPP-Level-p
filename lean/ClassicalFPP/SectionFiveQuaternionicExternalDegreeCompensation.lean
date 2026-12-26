import ClassicalFPP.SectionFiveQuaternionicLineDegreeCompensation
import ClassicalFPP.SectionFiveQuaternionicResidualCoefficient
import ClassicalFPP.SymmetricPowerLinearEquiv

/-! Reduced-norm compensation on the entire quaternionic external tensor coefficient. -/

noncomputable section
open Langlands.RealCoveringGroups
open scoped Quaternion TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

/-- The literal line representation is the raw symmetric defining
representation times the compensating reduced-norm character, as an
equality of endomorphisms of the entire symmetric power. -/
theorem quaternionicLineComplexInducing_degree_compensation
    (k : ℕ) (x : ℝ) (q : ℍˣ) :
    quaternionicLineComplexInducing k x q =
      quaternionicReducedNormPower (x - (k : ℝ) / 2) q •
        symmetricPowerLinearMap (quaternionicLineComplexLeft q) k := by
  apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin k) (ℂ × ℂ))
  intro v
  simpa only [LinearMap.smul_apply, symmetricPowerLinearMap_tprod, Function.comp_def] using
    quaternionicLineComplexInducing_tprod_degree_compensation k x q v

/-- On every original quaternionic Levi factor, the entire external
coefficient is the raw external symmetric action times the product of
the compensating reduced-norm characters. Empty products and degree
zero are included. -/
theorem quaternionicResidualInducingCoefficient_degree_compensation
    {s m : ℕ} (lam : Weight s) (x : Fin s → ℝ)
    (g : (Fin s → ℍˣ) × endQuaternionUnitaryGroup m) :
    quaternionicResidualInducingCoefficient lam x g =
      (∏ i, quaternionicReducedNormPower (x i - (lam i : ℝ) / 2) (g.1 i)) •
        PiTensorProduct.map (fun i ↦
          symmetricPowerLinearMap (quaternionicLineComplexLeft (g.1 i)) (lam i)) := by
  apply LinearMap.ext_on_range (PiTensorProduct.span_tprod_eq_top
    (R := ℂ) (s := fun i : Fin s ↦ Sym[ℂ]^(lam i) (ℂ × ℂ)))
  intro v
  change PiTensorProduct.map (fun i ↦ quaternionicLineComplexInducing (lam i) (x i) (g.1 i))
      (PiTensorProduct.tprod ℂ v) = _
  simp only [LinearMap.smul_apply, PiTensorProduct.map_tprod,
    quaternionicLineComplexInducing_degree_compensation]
  exact (PiTensorProduct.tprod ℂ).map_smul_univ _ _

end ClassicalFPP.SectionFive
