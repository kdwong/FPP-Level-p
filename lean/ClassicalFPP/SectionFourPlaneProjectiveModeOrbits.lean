import ClassicalFPP.SectionFourPlaneProjectiveAnalytic
import ClassicalFPP.SectionFourPlaneProjectiveModes
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

/-! Smooth orbit maps of the even projective-line modes. -/

noncomputable section

open scoped ContDiff Manifold Matrix.Norms.Operator ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

local notation "MR" => Matrix (Fin 2) (Fin 2) ℝ
local notation "G" => Matrix.GeneralLinearGroup (Fin 2) ℝ
local notation "B" => C(Circle, ℂ)
local notation "L" => ℂ →L[ℝ] ℂ

private local instance : FiniteDimensional ℝ ℂ := Module.Finite.of_basis Complex.basisOneI
private local instance : CompleteSpace MR := FiniteDimensional.complete ℝ MR

private local instance : ChartedSpace MR G := by
  change ChartedSpace MR MRˣ
  infer_instance

/-- The original real matrix as a continuous linear operator in the
coordinate $x+iy$. -/
def planeMatrixOperator : MR →L[ℝ] L :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (Matrix.toLinAlgEquiv Complex.basisOneI).toLinearMap).toContinuousLinearMap

@[simp] theorem planeMatrixOperator_apply_matrix (g : G) (z : ℂ) :
    planeMatrixOperator g.val z = planeRealLinear g z := by
  rfl

private theorem planeMatrixOperator_ne_zero (g : G) (u : Circle) :
    planeMatrixOperator g.val (u : ℂ) ≠ 0 := by
  rw [planeMatrixOperator_apply_matrix]
  let A := (Matrix.GeneralLinearGroup.toLin' Complex.basisOneI g).toLinearEquiv
  intro h
  change A (u : ℂ) = 0 at h
  exact u.coe_ne_zero (A.injective (h.trans (map_zero A).symm))

private def planeProjectivePower : ℤ → L → B
  | .ofNat n, T => planeProjectiveSquare T ^ n
  | .negSucc n, T => planeCircleConjugation (planeProjectiveSquare T) ^ (n + 1)

private theorem analyticAt_planeProjectivePower (m : ℤ) (T : L) (hT : ∀ u : Circle, T (u : ℂ) ≠ 0) :
    AnalyticAt ℝ (planeProjectivePower m) T := by
  cases m with
  | ofNat n => exact (analyticAt_planeProjectiveSquare T hT).pow n
  | negSucc n =>
    exact ((planeCircleConjugation.analyticAt _).comp (analyticAt_planeProjectiveSquare T hT)).pow _

private theorem planeProjectivePower_apply (m : ℤ) (g : G) (u : Circle) :
    planeProjectivePower m (planeMatrixOperator g.val) u =
      ((planeProjectiveCircleMap g u : ℂ) ^ (2 * m)) := by
  let v := planeProjectiveCircleMap g u
  have hv : planeProjectiveSquare (planeMatrixOperator g.val) u = (v : ℂ) ^ 2 := by
    rw [planeProjectiveSquare_apply _ (planeMatrixOperator_ne_zero g), planeMatrixOperator_apply_matrix]
    exact congrArg (fun z : ℂ ↦ z ^ 2) (planeProjectiveCircleMap_coe g u).symm
  change _ = (v : ℂ) ^ (2 * m)
  cases m with
  | ofNat n =>
    simp only [planeProjectivePower, ContinuousMap.pow_apply, hv, Int.ofNat_eq_natCast]
    rw [← pow_mul]
    norm_cast
  | negSucc n =>
    have hn : (2 : ℤ) * Int.negSucc n = -((2 * (n + 1) : ℕ) : ℤ) := by push_cast; omega
    simp only [planeProjectivePower, ContinuousMap.pow_apply, planeCircleConjugation_apply, hv,
      map_pow, hn, zpow_neg, zpow_natCast]
    rw [← Circle.coe_inv_eq_conj, Circle.coe_inv, ← pow_mul, inv_pow]

/-- Each even Laurent mode has a smooth orbit map into the normed
projective-line coefficient space. -/
theorem contMDiff_planeProjectiveMode_orbit (m : ℤ) :
    ContMDiff 𝓘(ℝ, MR) 𝓘(ℝ, planeBasedEvenFunctions) ∞
      (fun g : G ↦ planeProjectiveFunctionRepresentation g (planeProjectiveMode m)) := by
  let A (g : G) : L := planeMatrixOperator g⁻¹.val
  have hA : ContMDiff 𝓘(ℝ, MR) 𝓘(ℝ, L) ∞ A :=
    planeMatrixOperator.contMDiff.comp (Units.contMDiff_val.comp (contMDiff_inv 𝓘(ℝ, MR) ∞))
  have hf : ContMDiff 𝓘(ℝ, MR) 𝓘(ℝ, B) ∞ (fun g : G ↦ planeProjectivePower m (A g)) := by
    intro g
    exact ((analyticAt_planeProjectivePower m (A g)
      (planeMatrixOperator_ne_zero g⁻¹)).contDiffAt.contMDiffAt).comp g hA.contMDiffAt
  have hP : ContMDiff 𝓘(ℝ, MR) 𝓘(ℝ, planeBasedEvenFunctions) ∞
      (fun g : G ↦ planeBasedEvenProjection (planeProjectivePower m (A g))) :=
    (planeBasedEvenProjection.restrictScalars ℝ).contMDiff.comp hf
  convert hP using 1
  funext g
  apply Subtype.ext
  ext u
  let f := planeProjectivePower m (A g)
  have he (v : Circle) : f v = (planeProjectiveMode m).val (planeProjectiveCircleMap g⁻¹ v) + 1 := by
    change planeProjectivePower m (planeMatrixOperator g⁻¹.val) v = _
    rw [planeProjectivePower_apply, planeProjectiveMode_apply, sub_add_cancel]
  have hEven (v : Circle) : f (-v) = f v := by
    rw [he (-v), he v, planeProjectiveCircleMap_neg, (planeProjectiveMode m).property.2]
  change (planeProjectiveFunctionRepresentation g (planeProjectiveMode m)).val u =
    (planeBasedEvenProjection f).val u
  rw [planeProjectiveFunctionRepresentation_apply, planeBasedEvenProjection_apply_of_even _ hEven]
  rw [he u, he 1]
  abel


/-- Every finite linear combination of even modes has a smooth orbit map. -/
theorem contMDiff_planeProjective_orbit_of_mem_span (f : planeBasedEvenFunctions)
    (hf : f ∈ Submodule.span ℂ (Set.range planeProjectiveMode)) :
    ContMDiff 𝓘(ℝ, MR) 𝓘(ℝ, planeBasedEvenFunctions) ∞
      (fun g : G ↦ planeProjectiveFunctionRepresentation g f) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨m, rfl⟩ := hf
    exact contMDiff_planeProjectiveMode_orbit m

  | zero =>
    exact (contMDiff_const : ContMDiff 𝓘(ℝ, MR) 𝓘(ℝ, planeBasedEvenFunctions) ∞
      (fun _ : G ↦ (0 : planeBasedEvenFunctions))).congr (fun g ↦ map_zero (planeProjectiveFunctionRepresentation g))
  | add f h _ _ hf hh =>
    exact (hf.add hh).congr (fun g ↦ map_add (planeProjectiveFunctionRepresentation g) f h)
  | smul c f _ hf =>
    let S := (c • ContinuousLinearMap.id ℂ planeBasedEvenFunctions).restrictScalars ℝ
    exact (S.contMDiff.comp hf).congr (fun g ↦ map_smul (planeProjectiveFunctionRepresentation g) c f)


end ClassicalFPP.SectionFour.RealPlane
