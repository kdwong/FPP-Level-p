import ClassicalFPP.SectionSixRealCompactCartan
import Mathlib.LinearAlgebra.BilinearForm.Hom

/-! The real compact-weight space and its positive coordinate form. -/

noncomputable section
open Matrix Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct BigOperators
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

section Dual
variable {I H : Type*} [Fintype I] [DecidableEq I] [AddCommGroup H] [Module ℂ H]
  (q : H ≃ₗ[ℂ] (I → ℂ))

theorem coordinate_dual_evaluation (μ : Module.Dual ℂ H) (T : H) :
    μ T = ∑ p : I, (Basis.ofEquivFun q).dualBasis.repr μ p * q T p := by
  have he := congrArg (fun ν : Module.Dual ℂ H ↦ ν T) ((Basis.ofEquivFun q).dualBasis.sum_repr μ)
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, Basis.dualBasis_apply,
    Basis.ofEquivFun_repr_apply, smul_eq_mul] using he.symm

theorem coordinate_dual_real_iff (μ : Module.Dual ℂ H) :
    (∀ p, ((Basis.ofEquivFun q).dualBasis.repr μ p).im = 0) ↔
      ∀ T : H, (∀ p, (q T p).im = 0) → (μ T).im = 0 := by
  constructor
  · intro hμ T hT
    change Complex.imLm (μ T) = 0
    rw [coordinate_dual_evaluation q μ T, map_sum]
    apply Finset.sum_eq_zero
    intro p _
    change (((Basis.ofEquivFun q).dualBasis.repr μ p) * q T p).im = 0
    simp only [Complex.mul_im, hμ p, hT p, mul_zero, zero_mul, zero_add]
  · intro h p
    rw [Basis.dualBasis_repr]
    apply h
    intro k
    simp only [Basis.coe_ofEquivFun, LinearEquiv.apply_symm_apply]
    simp only [Pi.single_apply]
    split_ifs <;> rfl

end Dual

def realFunctionComplexEmbedding (I : Type*) : (I → ℝ) →ₗ[ℝ] (I → ℂ) :=
  LinearMap.pi (fun p ↦ (Algebra.linearMap ℝ ℂ).comp (LinearMap.proj p))

section WeightMap
variable {I V : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℂ V]
  [Module ℝ V] [IsScalarTower ℝ ℂ V] (e : Basis I ℂ V)

def realCoordinateWeightMap : (I → ℝ) →ₗ[ℝ] V :=
  (e.equivFun.symm.toLinearMap.restrictScalars ℝ).comp (realFunctionComplexEmbedding I)

theorem realCoordinateWeightMap_coordinates (t : I → ℝ) :
    e.equivFun (realCoordinateWeightMap e t) = fun p ↦ (t p : ℂ) := by
  change e.equivFun (e.equivFun.symm (realFunctionComplexEmbedding I t)) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem realCoordinateWeightMap_coefficients (t : I → ℝ) (p : I) :
    e.repr (realCoordinateWeightMap e t) p = (t p : ℂ) := by
  change e.equivFun (realCoordinateWeightMap e t) p = (t p : ℂ)
  rw [realCoordinateWeightMap_coordinates]

theorem realCoordinateWeightMap_injective : Function.Injective (realCoordinateWeightMap e) := by
  intro t s he
  have hc := congrArg e.equivFun he
  rw [realCoordinateWeightMap_coordinates, realCoordinateWeightMap_coordinates] at hc
  funext p
  exact Complex.ofReal_injective (congrFun hc p)

theorem realCoordinateWeightMap_range_iff (μ : V) :
    (∃ t : I → ℝ, realCoordinateWeightMap e t = μ) ↔ ∀ p, (e.repr μ p).im = 0 := by
  constructor
  · rintro ⟨t, rfl⟩ p
    rw [realCoordinateWeightMap_coefficients]
    exact Complex.ofReal_im _
  · intro hμ
    refine ⟨fun p ↦ (e.repr μ p).re, e.equivFun.injective ?_⟩
    funext p
    change e.repr (realCoordinateWeightMap e (fun p ↦ (e.repr μ p).re)) p = e.repr μ p
    rw [realCoordinateWeightMap_coefficients]
    apply Complex.ext
    · simp
    · simp [hμ p]

end WeightMap

universe u
variable (E I F K : Type u) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)]
  (P : CartanPair A₀ (SignatureRealLieAlgebra E I F K))
  (hθ : P.theta = signatureRealCartan E I F K)
  {B : Type u} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan E I F K P)

theorem signature_isRealWeight_iff_real_coordinate_evaluation (μ : Module.Dual ℂ D.h) :
    C.IsRealWeight μ ↔ ∀ T : D.h,
      (∀ p, (signatureChosenCompactCartanEquiv E I F K P D hθ hD T p).im = 0) → (μ T).im = 0 := by
  constructor
  · intro hμ T hT
    let q := signatureChosenCompactCartanEquiv E I F K P D hθ hD
    let t : I ⊕ K → ℝ := fun p ↦ (q T p).re
    have ht : q.symm (fun p ↦ (t p : ℂ)) = T := by
      apply q.injective
      rw [LinearEquiv.apply_symm_apply]
      funext p
      apply Complex.ext
      · simp [t]
      · simpa only [Complex.ofReal_im] using (hT p).symm
    let Y : P.kReal := ⟨signatureRotation E I F K (fun i ↦ t (.inl i)) (fun k ↦ t (.inr k)),
      signatureRotation_mem_kReal E I F K P hθ t⟩
    have he := signature_compact_real_coordinates_ambient E I F K P hθ D hD t
    change signatureCompactCartanAmbient E I F K P D (q.symm (fun p ↦ (t p : ℂ))) = _ at he
    rw [ht] at he
    exact hμ T Y he
  · intro hμ T Y hT
    apply hμ T
    exact signature_compact_coordinates_real_of_pure_imaginary E I F K P hθ D hD T Y hT

theorem signature_isRealWeight_iff_real_coefficients (μ : Module.Dual ℂ D.h) :
    C.IsRealWeight μ ↔ ∀ p,
      ((signatureChosenCompactDualBasis E I F K P D hθ hD).repr μ p).im = 0 := by
  exact (signature_isRealWeight_iff_real_coordinate_evaluation E I F K P hθ D Q C hD μ).trans
    (coordinate_dual_real_iff (signatureChosenCompactCartanEquiv E I F K P D hθ hD) μ).symm

theorem signature_isRealWeight_realCoordinateWeightMap (t : I ⊕ K → ℝ) :
    C.IsRealWeight (realCoordinateWeightMap (signatureChosenCompactDualBasis E I F K P D hθ hD) t) := by
  apply (signature_isRealWeight_iff_real_coefficients E I F K P hθ D Q C hD _).mpr
  intro p
  rw [realCoordinateWeightMap_coefficients]
  exact Complex.ofReal_im _

theorem signature_isRealWeight_iff_exists_real_coordinates (μ : Module.Dual ℂ D.h) :
    C.IsRealWeight μ ↔ ∃ t : I ⊕ K → ℝ,
      realCoordinateWeightMap (signatureChosenCompactDualBasis E I F K P D hθ hD) t = μ := by
  exact (signature_isRealWeight_iff_real_coefficients E I F K P hθ D Q C hD μ).trans
    (realCoordinateWeightMap_range_iff (signatureChosenCompactDualBasis E I F K P D hθ hD) μ).symm

def signatureCoordinateWeightForm : LinearMap.BilinForm ℝ (I ⊕ K → ℝ) :=
  D.weightForm.compl₁₂
    (realCoordinateWeightMap (signatureChosenCompactDualBasis E I F K P D hθ hD))
    (realCoordinateWeightMap (signatureChosenCompactDualBasis E I F K P D hθ hD))

theorem signatureCoordinateWeightForm_symmetric :
    (signatureCoordinateWeightForm E I F K P hθ D hD).IsSymm := by
  refine ⟨?_⟩
  intro t s
  exact D.symmetric.eq _ _

theorem signatureCoordinateWeightForm_positive (t : I ⊕ K → ℝ) (ht : t ≠ 0) :
    0 < signatureCoordinateWeightForm E I F K P hθ D hD t t := by
  apply D.positive
  intro hz
  apply ht
  apply realCoordinateWeightMap_injective (signatureChosenCompactDualBasis E I F K P D hθ hD)
  exact hz.trans (map_zero _).symm

theorem signatureCoordinateWeightForm_agrees_full (t s : I ⊕ K → ℝ) :
    signatureCoordinateWeightForm E I F K P hθ D hD t s =
      (C.form.form
        ((realCoordinateWeightMap (signatureChosenCompactDualBasis E I F K P D hθ hD) t).comp C.projectCompact)
        ((realCoordinateWeightMap (signatureChosenCompactDualBasis E I F K P D hθ hD) s).comp C.projectCompact)).re := by
  exact C.form_agrees _ _
    (signature_isRealWeight_realCoordinateWeightMap E I F K P hθ D Q C hD t)
    (signature_isRealWeight_realCoordinateWeightMap E I F K P hθ D Q C hD s)

end ClassicalFPP.SectionSix
