import ClassicalFPP.SplitSymplecticEndRealCompact
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroupLieStructure
import TauCeti.Geometry.Lie.AutomaticSmoothness
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.Topology.Algebra.Star.Unitary
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticCompactLieStructure

/-! Smooth unitary coordinates transported from the real compact symplectic group. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups
open scoped Manifold ContDiff Matrix.Norms.Operator

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SplitSymplecticEnd

private local instance endUnitaryRealModule (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

private local instance endUnitaryRealTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

variable {I : Type*} [Fintype I] [LinearOrder I]

theorem endUnitary_toUnits_continuous :
    Continuous (Unitary.toUnits : Matrix.unitaryGroup I ℂ →*
      (Matrix I I ℂ)ˣ) := by
  apply Units.continuous_iff.mpr
  constructor
  · exact continuous_subtype_val
  · change Continuous (fun U : Matrix.unitaryGroup I ℂ ↦ star U.val)
    exact continuous_star.comp continuous_subtype_val

/-- A real compact symplectic Lie atlas induces a Lie atlas on its unitary
matrix realization, with smooth inclusion into complex matrices. -/
theorem exists_endUnitary_smooth_atlas (r : ℕ)
    (d : ℕ) (c : ChartedSpace (Fin d → ℝ) (symplecticOrthogonalSubgroup (Fin r)))
    (hLie : letI := c
      LieGroup 𝓘(ℝ, Fin d → ℝ) ∞ (symplecticOrthogonalSubgroup (Fin r))) :
    ∃ cU : ChartedSpace (Fin d → ℝ) (Matrix.unitaryGroup (Fin r) ℂ),
      letI := cU
      LieGroup 𝓘(ℝ, Fin d → ℝ) ∞ (Matrix.unitaryGroup (Fin r) ℂ) ∧
      ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Matrix (Fin r) (Fin r) ℂ) ∞
        (fun U : Matrix.unitaryGroup (Fin r) ℂ ↦ U.val) := by
  letI := c
  letI : LieGroup 𝓘(ℝ, Fin d → ℝ) ∞ (symplecticOrthogonalSubgroup (Fin r)) := hLie
  let e := endUnitaryRealCompactHomeomorph (I := Fin r)
  let cU : ChartedSpace (Fin d → ℝ) (Matrix.unitaryGroup (Fin r) ℂ) :=
    localHomeomorphPullbackChartedSpace e.isLocalHomeomorph
  letI := cU
  let hU : LieGroup 𝓘(ℝ, Fin d → ℝ) ∞ (Matrix.unitaryGroup (Fin r) ℂ) :=
    localHomeomorphPullback_lieGroup e.toMulEquiv.toMonoidHom e.isLocalHomeomorph
  letI := hU
  have hto : ContMDiff 𝓘(ℝ, Fin d → ℝ)
      𝓘(ℝ, Matrix (Fin r) (Fin r) ℂ) ∞
      (Unitary.toUnits : Matrix.unitaryGroup (Fin r) ℂ →*
        (Matrix (Fin r) (Fin r) ℂ)ˣ) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom
      (Unitary.toUnits : Matrix.unitaryGroup (Fin r) ℂ →*
        (Matrix (Fin r) (Fin r) ℂ)ˣ) endUnitary_toUnits_continuous
  refine ⟨cU, hU, ?_⟩
  exact Units.contMDiff_val.comp hto

/-- Every standard finite-dimensional unitary matrix group admits a Lie
group structure for which the defining matrix inclusion is smooth. -/
theorem exists_endUnitary_standard_smooth_atlas (r : ℕ) :
    ∃ d : ℕ, ∃ cU : ChartedSpace (Fin d → ℝ) (Matrix.unitaryGroup (Fin r) ℂ),
      letI := cU
      LieGroup 𝓘(ℝ, Fin d → ℝ) ∞ (Matrix.unitaryGroup (Fin r) ℂ) ∧
      ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Matrix (Fin r) (Fin r) ℂ) ∞
        (fun U : Matrix.unitaryGroup (Fin r) ℂ ↦ U.val) := by
  obtain ⟨d, c, hc⟩ := exists_symplecticOrthogonalSubgroup_lieStructure r
  obtain ⟨cU, hU, hs⟩ := exists_endUnitary_smooth_atlas r d c hc
  exact ⟨d, cU, hU, hs⟩

end ClassicalFPP.SplitSymplecticEnd
