import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoinducedPiProductLieAction
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! Differentiation of the full inducing coefficient from the finite tensor of
its factor orbit maps. -/

noncomputable section

open Langlands.RealCoveringGroups
open scoped TensorProduct PiTensorProduct Manifold

namespace ClassicalFPP

variable {I L : Type*} [Fintype I] [DecidableEq I]
  [AddCommMonoid L] [Module ℂ L]
  {V W : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℂ (W i)]
  [∀ i, NormedSpace ℝ (W i)] [∀ i, IsScalarTower ℝ ℂ (W i)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E]

/-- The tensor of the prescribed embeddings, evaluated in the given
normed coefficient space. -/
def tensorCoefficientMap
    (B : ContinuousMultilinearMap ℂ W E) (j : ∀ i, V i →ₗ[ℂ] W i) :
    (⨂[ℂ] i, V i) →ₗ[ℂ] E :=
  PiTensorProduct.lift (B.toMultilinearMap.compLinearMap j)

omit [Fintype I] [DecidableEq I] [∀ i, NormedSpace ℝ (W i)] [∀ i, IsScalarTower ℝ ℂ (W i)]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
@[simp] theorem tensorCoefficientMap_tprod
    (B : ContinuousMultilinearMap ℂ W E) (j : ∀ i, V i →ₗ[ℂ] W i)
    (v : ∀ i, V i) :
    tensorCoefficientMap B j (PiTensorProduct.tprod ℂ v) = B (fun i ↦ j i (v i)) := by
  simp [tensorCoefficientMap]

/-- The compact intertwining identity on pure tensors determines the
intertwiner on the full tensor coefficient. -/
theorem tensorCoefficientMap_intertwines
    (B : ContinuousMultilinearMap ℂ W E) (j : ∀ i, V i →ₗ[ℂ] W i)
    (s : ∀ i, Module.End ℂ (V i)) (T : Module.End ℂ E)
    (h : ∀ v : ∀ i, V i, B (fun i ↦ j i (s i (v i))) = T (B (fun i ↦ j i (v i)))) :
    (tensorCoefficientMap B j).comp (PiTensorProduct.map s) =
      T.comp (tensorCoefficientMap B j) := by
  apply PiTensorProduct.ext
  ext v
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, PiTensorProduct.map_tprod,
    tensorCoefficientMap_tprod]
  exact h v

/-- If each factor orbit curve intertwines its infinitesimal operator,
the full normalized tensor orbit intertwines the sum of those operators
and the derivative of the scalar normalization. -/
theorem hasDerivAt_normalizedTensorCoefficient
    (B : ContinuousMultilinearMap ℂ W E) (j : ∀ i, V i →ₗ[ℂ] W i)
    (d : ∀ i, L →ₗ[ℂ] Module.End ℂ (V i)) (X : L)
    (g : ∀ i, ℝ → Module.End ℂ (W i)) (T : ℝ → Module.End ℂ E)
    (χ : ℝ → ℂ) (κ : ℂ) (hχ : HasDerivAt χ κ 0) (hχ₀ : χ 0 = 1)
    (hg₀ : ∀ i v, g i 0 (j i v) = j i v)
    (hg : ∀ i v, HasDerivAt (fun t ↦ g i t (j i v)) (j i (d i X v)) 0)
    (hT : ∀ t (v : ∀ i, V i),
      T t (tensorCoefficientMap B j (PiTensorProduct.tprod ℂ v)) =
        χ t • B (fun i ↦ g i t (j i (v i))))
    (z : ⨂[ℂ] i, V i) :
    HasDerivAt (fun t ↦ T t (tensorCoefficientMap B j z))
      (tensorCoefficientMap B j (piTensorProductDifferential d X z) +
        κ • tensorCoefficientMap B j z) 0 := by
  let a := tensorCoefficientMap B j
  let D := piTensorProductDifferential d X
  have hpure (v : ∀ i, V i) :
      HasDerivAt (fun t ↦ T t (a (PiTensorProduct.tprod ℂ v)))
        (a (D (PiTensorProduct.tprod ℂ v)) + κ • a (PiTensorProduct.tprod ℂ v)) 0 := by
    let u (t : ℝ) (i : I) := g i t (j i (v i))
    let u' (i : I) := j i (d i X (v i))
    have hu : HasDerivAt u u' 0 := hasDerivAt_pi.mpr (fun i ↦ hg i (v i))
    have hu₀ : u 0 = fun i ↦ j i (v i) := funext (fun i ↦ hg₀ i (v i))
    have hB := ((B.restrictScalars ℝ).hasFDerivAt (u 0)).comp_hasDerivAt 0 hu
    have hsum : (B.restrictScalars ℝ).linearDeriv (u 0) u' =
        a (D (PiTensorProduct.tprod ℂ v)) := by
      rw [ContinuousMultilinearMap.linearDeriv_apply, hu₀]
      change (∑ i, B (Function.update (fun j₀ ↦ j j₀ (v j₀)) i (u' i))) =
        tensorCoefficientMap B j (piTensorProductDifferential d X (PiTensorProduct.tprod ℂ v))
      rw [piTensorProductDifferential_tprod, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [tensorCoefficientMap_tprod]
      apply congrArg B
      funext l
      exact (Function.apply_update (fun q w ↦ j q w) v i (d i X (v i)) l).symm
    have hprod := hχ.smul (hsum ▸ hB)
    rw [hχ₀, one_smul] at hprod
    have hv : ((B.restrictScalars ℝ) ∘ u) 0 = a (PiTensorProduct.tprod ℂ v) := by
      rw [Function.comp_apply, hu₀]
      exact (tensorCoefficientMap_tprod B j v).symm
    have he : (χ • ((B.restrictScalars ℝ) ∘ u)) =
        (fun t ↦ T t (a (PiTensorProduct.tprod ℂ v))) := funext (fun t ↦ (hT t v).symm)
    rw [hv, he] at hprod
    exact hprod
  induction z using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    have hr := (hpure v).const_smul r
    change HasDerivAt (fun t ↦ r • T t (a (PiTensorProduct.tprod ℂ v)))
      (r • (a (D (PiTensorProduct.tprod ℂ v)) + κ • a (PiTensorProduct.tprod ℂ v))) 0 at hr
    simpa only [a, D, map_smul, smul_add, smul_comm κ r] using hr
  | add x y hx hy =>
    have hxy := hx.add hy
    change HasDerivAt (fun t ↦ T t (a x) + T t (a y))
      ((a (D x) + κ • a x) + (a (D y) + κ • a y)) 0 at hxy
    simpa only [map_add, smul_add, add_add_add_comm] using hxy

/-- The factor orbit derivatives along a curve determine the manifold
differential of the full normalized inducing orbit in the direction of
its initial tangent vector. -/
theorem mfderiv_normalizedTensorCoefficient_of_curve
    {G M H : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G]
    {IG : ModelWithCorners ℝ M H}
    (B : ContinuousMultilinearMap ℂ W E) (j : ∀ i, V i →ₗ[ℂ] W i)
    (d : ∀ i, L →ₗ[ℂ] Module.End ℂ (V i)) (X : L)
    (T : G → Module.End ℂ E) (γ : ℝ → G) {x : G} (Y : TangentSpace IG x)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) IG γ 0) (hγ₀ : γ 0 = x)
    (hY : mfderiv 𝓘(ℝ, ℝ) IG γ 0 (1 : ℝ) = Y)
    (hSmooth : ∀ z, MDifferentiableAt IG 𝓘(ℝ, E) (fun p ↦ T p (tensorCoefficientMap B j z)) x)
    (g : ∀ i, ℝ → Module.End ℂ (W i))
    (χ : ℝ → ℂ) (κ : ℂ) (hχ : HasDerivAt χ κ 0) (hχ₀ : χ 0 = 1)
    (hg₀ : ∀ i v, g i 0 (j i v) = j i v)
    (hg : ∀ i v, HasDerivAt (fun t ↦ g i t (j i v)) (j i (d i X v)) 0)
    (hT : ∀ t (v : ∀ i, V i),
      T (γ t) (tensorCoefficientMap B j (PiTensorProduct.tprod ℂ v)) =
        χ t • B (fun i ↦ g i t (j i (v i))))
    (z : ⨂[ℂ] i, V i) :
    mfderiv IG 𝓘(ℝ, E) (fun p ↦ T p (tensorCoefficientMap B j z)) x Y =
      tensorCoefficientMap B j (piTensorProductDifferential d X z) +
        κ • tensorCoefficientMap B j z := by
  have h := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, ℝ)) (I' := IG) (I'' := 𝓘(ℝ, E))
    (0 : ℝ) (hSmooth z) hγ hγ₀ (1 : ℝ)
  rw [hY, mfderiv_eq_fderiv] at h
  change deriv (fun t ↦ T (γ t) (tensorCoefficientMap B j z)) 0 =
    mfderiv IG 𝓘(ℝ, E) (fun p ↦ T p (tensorCoefficientMap B j z)) x Y at h
  exact h.symm.trans (hasDerivAt_normalizedTensorCoefficient B j d X g (T ∘ γ)
    χ κ hχ hχ₀ hg₀ hg hT z).deriv

end ClassicalFPP

