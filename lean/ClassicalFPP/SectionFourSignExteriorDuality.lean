import ClassicalFPP.SectionFourSignExteriorFlags
import ClassicalFPP.SectionFourSignFibreDual
import ClassicalFPP.RationalDeterminantTensor
import ClassicalFPP.RegularHomTranslation

/-! The inverse-determinant exterior realization of the dual when no
discrete planes are present. -/

noncomputable section

open Module WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n a k : ℕ}
local notation "V₀" => (Fin n → ℂ)
local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "d₀" => centralNativeCompactDefining n

/-- The zero exterior column is scalar multiplication in the
complementary exterior pairing. -/
def signExteriorZeroVolumePair (ω : Module.Dual ℂ (⋀[ℂ]^(a + k) V₀)) :
    ((⋀[ℂ]^a V₀) ⊗[ℂ] (⋀[ℂ]^0 V₀)) →ₗ[ℂ] Module.Dual ℂ (⋀[ℂ]^k V₀) :=
  (exteriorVolumePair ω).comp ((TensorProduct.rid ℂ (⋀[ℂ]^a V₀)).toLinearMap.comp
    (TensorProduct.map LinearMap.id (exteriorPower.zeroEquiv ℂ V₀).toLinearMap))

@[simp] theorem signExteriorZeroVolumePair_tmul (ω : Module.Dual ℂ (⋀[ℂ]^(a + k) V₀))
    (x : ⋀[ℂ]^a V₀) (y : ⋀[ℂ]^0 V₀) :
    signExteriorZeroVolumePair ω (x ⊗ₜ[ℂ] y) =
      exteriorPower.zeroEquiv ℂ V₀ y • exteriorVolumePair ω x := by
  simp [signExteriorZeroVolumePair]

/-- A nonzero volume form identifies the zero-column exterior tensor
with the contragredient of the complementary exterior power. -/
def signExteriorZeroVolumeEquiv (hm : Module.finrank ℂ V₀ = a + k)
    (ω : Module.Dual ℂ (⋀[ℂ]^(a + k) V₀)) (hω : ω ≠ 0) :
    ((⋀[ℂ]^a V₀) ⊗[ℂ] (⋀[ℂ]^0 V₀)) ≃ₗ[ℂ] Module.Dual ℂ (⋀[ℂ]^k V₀) :=
  ((TensorProduct.congr (LinearEquiv.refl ℂ (⋀[ℂ]^a V₀))
    (exteriorPower.zeroEquiv ℂ V₀)).trans (TensorProduct.rid ℂ (⋀[ℂ]^a V₀))).trans
      (exteriorVolumeDuality hm ω hω)

theorem signExteriorZeroVolumeEquiv_apply (hm : Module.finrank ℂ V₀ = a + k)
    (ω : Module.Dual ℂ (⋀[ℂ]^(a + k) V₀)) (hω : ω ≠ 0)
    (x : (⋀[ℂ]^a V₀) ⊗[ℂ] (⋀[ℂ]^0 V₀)) :
    signExteriorZeroVolumeEquiv hm ω hω x = signExteriorZeroVolumePair ω x := rfl

/-- The dual of the prescribed sign coordinate is a nonzero multiple of
the wedge of the complementary axes, with the degree-zero column equal
to one. -/
theorem signExteriorZeroVolumeEquiv_symm_coord (hm : Module.finrank ℂ V₀ = a + k)
    (B : Basis (Fin n) ℂ V₀) (S : Set.powersetCard (Fin n) k) (T : Set.powersetCard (Fin n) a)
    (hT : T.val = S.valᶜ) (ω : Module.Dual ℂ (⋀[ℂ]^(a + k) V₀)) (hω : ω ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ (signExteriorZeroVolumeEquiv hm ω hω).symm ((B.exteriorPower k).coord S) =
      c • (B.exteriorPower a T ⊗ₜ[ℂ] (exteriorPower.zeroEquiv ℂ V₀).symm 1) := by
  classical
  obtain ⟨hc, he⟩ := exteriorVolumePair_compl_coord B hm S T hT ω hω
  let d := ω (wedgeProduct (B.exteriorPower a T) (B.exteriorPower k S))
  refine ⟨d⁻¹, inv_ne_zero hc, ?_⟩
  apply (signExteriorZeroVolumeEquiv hm ω hω).injective
  rw [LinearEquiv.apply_symm_apply, map_smul, signExteriorZeroVolumeEquiv_apply,
    signExteriorZeroVolumePair_tmul, LinearEquiv.apply_symm_apply, one_smul, he]
  exact (inv_smul_smul₀ hc _).symm

private theorem centralNativeDetEvaluation_eq_det (p : A →ₐ[ℂ] ℂ) :
    p (centralNativeDeterminant n : A) = (atPoint p d₀).det := by
  let B := Pi.basisFun ℂ (Fin n)
  let _ := d₀
  change p (Matrix.det (coefficientMatrix (C := A) B)) = (atPoint p d₀).det
  rw [← LinearMap.det_toMatrix B, p.map_det]
  congr 1
  ext i j
  change p ((coefficientMatrix (C := A) B) i j) = _
  rw [LinearMap.toMatrix_apply, coefficientMatrix_apply]
  exact matrixCoefficient_atPoint d₀ (toConv p) (B.coord i) (B j)

/-- The native inverse-determinant character cancels the determinant of
the defining action at each point. -/
theorem centralNativeDetInverse_mul_det (p : A →ₐ[ℂ] ℂ) :
    p (((centralNativeDeterminant n)⁻¹ : GroupLike ℂ A) : A) * (atPoint p d₀).det = 1 := by
  rw [← centralNativeDetEvaluation_eq_det p, ← map_mul, GroupLike.val_inv,
    (centralNativeDeterminant n).2.antipode_mul_cancel, map_one]

/-- Exterior volume duality intertwines the actual inverse-determinant
compact action with the contragredient compact action on the lowest
exterior type. -/
theorem signExteriorZeroVolumePair_atPoint (hm : Module.finrank ℂ V₀ = a + k)
    (ω : Module.Dual ℂ (⋀[ℂ]^(a + k) V₀)) (p : A →ₐ[ℂ] ℂ)
    (z : (⋀[ℂ]^a V₀) ⊗[ℂ] (⋀[ℂ]^0 V₀)) (w : ⋀[ℂ]^k V₀) :
    signExteriorZeroVolumePair ω (atPoint p (centralNativeExteriorTensorDetInverse n a 0) z) w =
      signExteriorZeroVolumePair ω z
        (atPoint ((toConv p)⁻¹).ofConv (centralNativeCompactExterior n k) w) := by
  let χ : GroupLike ℂ A := (centralNativeDeterminant n)⁻¹
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul x y =>
    let q := toConv p
    have hzero : exteriorPower.zeroEquiv ℂ V₀
        (exteriorPower.map 0 (atPoint p d₀) y) = exteriorPower.zeroEquiv ℂ V₀ y :=
      LinearMap.congr_fun (exteriorPower.zeroEquiv_naturality (atPoint p d₀)) y
    have hvol (z : ⋀[ℂ]^k V₀) :
        ω (wedgeProduct (exteriorPower.map a (atPoint p d₀) x) z) =
          (atPoint p d₀).det * ω (wedgeProduct x
            (atPoint (q⁻¹).ofConv (exteriorPowerComodule d₀ k) z)) := by
      let E := exteriorPowerComodule d₀ k
      have hinv : exteriorPower.map k (atPoint p d₀) (atPoint (q⁻¹).ofConv E z) = z := by
        rw [← exteriorPower_atPoint]
        change atPoint q.ofConv E (atPoint (q⁻¹).ofConv E z) = z
        rw [← atPoint_convMul, mul_inv_cancel, atPoint_convOne]
      have hmap : atPoint p (exteriorPowerComodule d₀ (a + k))
          (wedgeProduct x (atPoint (q⁻¹).ofConv E z)) =
          wedgeProduct (exteriorPower.map a (atPoint p d₀) x) z := by
        rw [exteriorPower_atPoint, wedgeProduct_natural, hinv]
      rw [← hmap, topExterior_atPoint_of_finrank_eq d₀ (a + k) hm, map_smul, smul_eq_mul]
    rw [exteriorTensorDetInverse_atPoint, map_smul, signExteriorZeroVolumePair_tmul, hzero,
      signExteriorZeroVolumePair_tmul]
    simp only [LinearMap.smul_apply, exteriorVolumePair_apply, smul_eq_mul]
    rw [hvol w]
    let u := ω (wedgeProduct x (atPoint (q⁻¹).ofConv (exteriorPowerComodule d₀ k) w))
    change p (χ : A) * (exteriorPower.zeroEquiv ℂ V₀ y * ((atPoint p d₀).det * u)) =
      exteriorPower.zeroEquiv ℂ V₀ y * u
    calc
      _ = (p (χ : A) * (atPoint p d₀).det) * (exteriorPower.zeroEquiv ℂ V₀ y * u) := by ring
      _ = _ := by rw [centralNativeDetInverse_mul_det, one_mul]

end ClassicalFPP.SectionFour
