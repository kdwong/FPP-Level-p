import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixDeterminantDifferential
import LieGroups.LinearLieAlgebra
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Matrix
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace ClassicalFPP.MatrixNormalization

section Determinant

variable {𝕜 n : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [Fintype n] [DecidableEq n]

private def rowDeterminant : ContinuousMultilinearMap 𝕜 (fun _ : n ↦ n → 𝕜) 𝕜 :=
  { Matrix.detRowAlternating.toMultilinearMap with cont := continuous_id.matrix_det }

theorem contDiff_det : ContDiff 𝕜 ∞ (Matrix.det : Matrix n n 𝕜 → 𝕜) := by
  let toRows : Matrix n n 𝕜 →L[𝕜] (n → n → 𝕜) :=
    (LinearMap.id : Matrix n n 𝕜 →ₗ[𝕜] (n → n → 𝕜)).toContinuousLinearMap
  exact (rowDeterminant (𝕜 := 𝕜) (n := n)).contDiff.comp toRows.contDiff

omit [CompleteSpace 𝕜] in
private theorem det_updateRow_one (i : n) (v : n → 𝕜) :
    (Matrix.updateRow (1 : Matrix n n 𝕜) i v).det = v i := by
  have hv : (∑ j : n, v j • (1 : Matrix n n 𝕜) j) = v := by
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.one_apply]
    simp
  have h := Matrix.det_updateRow_sum (1 : Matrix n n 𝕜) i v
  rw [hv, Matrix.det_one, smul_eq_mul, mul_one] at h
  exact h

theorem hasFDerivAt_det_one :
    HasFDerivAt (Matrix.det : Matrix n n 𝕜 → 𝕜)
      (Matrix.traceLinearMap n 𝕜 𝕜).toContinuousLinearMap (1 : Matrix n n 𝕜) := by
  let D := rowDeterminant (𝕜 := 𝕜) (n := n)
  let toRows : Matrix n n 𝕜 →L[𝕜] (n → n → 𝕜) :=
    (LinearMap.id : Matrix n n 𝕜 →ₗ[𝕜] (n → n → 𝕜)).toContinuousLinearMap
  have hD : (D.linearDeriv (toRows (1 : Matrix n n 𝕜))).comp toRows =
      (Matrix.traceLinearMap n 𝕜 𝕜).toContinuousLinearMap := by
    ext X
    change D.linearDeriv (toRows (1 : Matrix n n 𝕜)) (toRows X) = Matrix.trace X
    rw [ContinuousMultilinearMap.linearDeriv_apply]
    change (∑ i : n, (Matrix.updateRow (1 : Matrix n n 𝕜) i (X i)).det) = Matrix.trace X
    simp_rw [det_updateRow_one]
    rfl
  rw [← hD]
  exact (D.hasFDerivAt _).comp _ toRows.hasFDerivAt

end Determinant

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The original real logarithmic absolute determinant, written multiplicatively. -/
def logAbsDet : GL n ℝ →* Multiplicative ℝ where
  toFun g := Multiplicative.ofAdd (Real.log g.val.det)
  map_one' := by apply Multiplicative.toAdd.injective; simp
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    change Real.log (g * h).val.det = Real.log g.val.det + Real.log h.val.det
    rw [Units.val_mul, Matrix.det_mul, Real.log_mul g.det_ne_zero h.det_ne_zero]

theorem logAbsDet_apply (g : GL n ℝ) : (logAbsDet g).toAdd = Real.log g.val.det := rfl

theorem contMDiff_logAbsDet :
    ContMDiff 𝓘(ℝ, Matrix n n ℝ) 𝓘(ℝ, ℝ) ∞ (fun g : GL n ℝ ↦ (logAbsDet g).toAdd) := by
  change ContMDiff 𝓘(ℝ, Matrix n n ℝ) 𝓘(ℝ, ℝ) ∞ (fun g : GL n ℝ ↦ Real.log g.val.det)
  have hd := (contDiff_det (𝕜 := ℝ) (n := n)).contMDiff.comp Units.contMDiff_val
  intro g
  have hl : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ Real.log g.val.det :=
    (Real.contDiffAt_log.mpr g.det_ne_zero).contMDiffAt
  exact hl.comp g hd.contMDiffAt

theorem hasFDerivAt_log_det_one :
    HasFDerivAt (fun x : Matrix n n ℝ ↦ Real.log x.det)
      (Matrix.traceLinearMap n ℝ ℝ).toContinuousLinearMap (1 : Matrix n n ℝ) := by
  simpa only [Matrix.det_one, inv_one, one_smul] using
    (hasFDerivAt_det_one (𝕜 := ℝ) (n := n)).log (by simp)

theorem logAbsDet_eq_zero_of_orthogonal (g : GL n ℝ) (hg : g.valᵀ * g.val = 1) :
    (logAbsDet g).toAdd = 0 := by
  have h := congrArg Matrix.det hg
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  have hl := congrArg Real.log h
  rw [Real.log_mul g.det_ne_zero g.det_ne_zero, Real.log_one] at hl
  change Real.log g.val.det = 0
  linarith

theorem logAbsDet_differential
    {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    (ρ : G →* GL n ℝ) (hρ : ContMDiff I 𝓘(ℝ, Matrix n n ℝ) ∞ ρ)
    (X : GroupLieAlgebra I G) :
    mvfderiv I (fun g ↦ (logAbsDet (ρ g)).toAdd) 1 X =
      Matrix.trace (LieGroups.unitsLieAlgebraEquiv
        (LieGroups.homLieDifferential (I := I) (J := 𝓘(ℝ, Matrix n n ℝ)) ρ X)) := by
  let u : G → Matrix n n ℝ := fun g ↦ (ρ g).val
  have hu : ContMDiff I 𝓘(ℝ, Matrix n n ℝ) ∞ u := Units.contMDiff_val.comp hρ
  have hd := (hasFDerivAt_log_det_one (n := n)).hasMFDerivAt
  have h := mfderiv_comp_apply_of_eq (f := u) (g := fun x : Matrix n n ℝ ↦ Real.log x.det)
    (x := (1 : G)) hd.mdifferentiableAt (hu.mdifferentiableAt (by simp))
    (by simp [u]) X
  rw [hd.mfderiv] at h
  have hv := mfderiv_comp_apply_of_eq (f := ρ) (g := (Units.val : GL n ℝ → Matrix n n ℝ))
    (x := (1 : G)) ((Units.contMDiff_val (n := ∞)).mdifferentiableAt (by simp))
    (hρ.mdifferentiableAt (by simp)) (ρ.map_one) X
  have he := DFunLike.congr_fun
    (LieGroups.units_lieAlgebraModelEquiv_eq_mfderiv_val (A := Matrix n n ℝ))
    (LieGroups.homLieDifferential (I := I) (J := 𝓘(ℝ, Matrix n n ℝ)) ρ X)
  have hm : mfderiv I 𝓘(ℝ, Matrix n n ℝ) u 1 X =
      LieGroups.unitsLieAlgebraEquiv (LieGroups.homLieDifferential ρ X) := hv.trans he.symm
  calc
    _ = mfderiv I 𝓘(ℝ, ℝ) (fun g ↦ Real.log (u g).det) 1 X :=
      mvfderiv_apply_eq_mfderiv_apply (𝕜 := ℝ) (F := ℝ) (I := I)
        (fun g ↦ Real.log (u g).det) (1 : G) X
    _ = Matrix.trace (mfderiv I 𝓘(ℝ, Matrix n n ℝ) u 1 X) := h
    _ = _ := congrArg Matrix.trace hm

end ClassicalFPP.MatrixNormalization
