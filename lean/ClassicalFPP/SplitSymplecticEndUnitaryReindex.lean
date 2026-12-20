import ClassicalFPP.SplitSymplecticEndUnitaryAtlas
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Topology.Instances.Matrix

/-! Smooth unitary matrix groups on arbitrary finite coordinate sets. -/

noncomputable section
open Matrix Topology Langlands.RealCoveringGroups
open scoped Manifold ContDiff Matrix.Norms.Operator

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SplitSymplecticEnd

private local instance endReindexRealModule (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

private local instance endReindexRealTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Simultaneous row and column reindexing preserves multiplication and
the conjugate transpose. -/
def endMatrixReindexStarHom (e : I ≃ J) :
    Matrix I I ℂ →⋆* Matrix J J ℂ where
  toFun := Matrix.reindex e e
  map_one' := (Matrix.reindexRingEquiv ℂ e).map_one
  map_mul' A B := (Matrix.reindexRingEquiv ℂ e).map_mul A B
  map_star' A := (Matrix.conjTranspose_reindex e e A).symm

/-- Reindexing identifies unitary groups on equivalent finite coordinate sets. -/
def endUnitaryReindex (e : I ≃ J) :
    Matrix.unitaryGroup I ℂ ≃* Matrix.unitaryGroup J ℂ where
  toFun := Unitary.map (endMatrixReindexStarHom e)
  invFun := Unitary.map (endMatrixReindexStarHom e.symm)
  left_inv U := by
    apply Subtype.ext
    ext i j
    simp [endMatrixReindexStarHom, Matrix.reindex_apply]
  right_inv U := by
    apply Subtype.ext
    ext i j
    simp [endMatrixReindexStarHom, Matrix.reindex_apply]
  map_mul' U V := map_mul (Unitary.map (endMatrixReindexStarHom e)) U V

theorem endUnitaryReindex_matrix (e : I ≃ J) (U : Matrix.unitaryGroup I ℂ) :
    (endUnitaryReindex e U).val = Matrix.reindex e e U.val := rfl

/-- Reindexing preserves the matrix topology of the unitary group. -/
def endUnitaryReindexHomeomorph (e : I ≃ J) :
    Matrix.unitaryGroup I ℂ ≃ₜ* Matrix.unitaryGroup J ℂ where
  __ := endUnitaryReindex e
  continuous_toFun := by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    change Continuous (fun U : Matrix.unitaryGroup I ℂ ↦ Matrix.reindex e e U.val)
    exact continuous_subtype_val.matrix_reindex e e
  continuous_invFun := by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    change Continuous (fun U : Matrix.unitaryGroup J ℂ ↦ Matrix.reindex e.symm e.symm U.val)
    exact continuous_subtype_val.matrix_reindex e.symm e.symm

theorem endUnitary_toUnits_continuous_finite (I : Type*) [Fintype I] [DecidableEq I] :
    Continuous (Unitary.toUnits : Matrix.unitaryGroup I ℂ →*
      (Matrix I I ℂ)ˣ) := by
  apply Units.continuous_iff.mpr
  constructor
  · exact continuous_subtype_val
  · change Continuous (fun U : Matrix.unitaryGroup I ℂ ↦ star U.val)
    exact continuous_star.comp continuous_subtype_val

theorem endUnitary_matrix_smooth_of_lie (I : Type*) [Fintype I] [DecidableEq I]
    {d : ℕ} [ChartedSpace (Fin d → ℝ) (Matrix.unitaryGroup I ℂ)]
    [LieGroup 𝓘(ℝ, Fin d → ℝ) ∞ (Matrix.unitaryGroup I ℂ)] :
    ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Matrix I I ℂ) ∞
      (fun U : Matrix.unitaryGroup I ℂ ↦ U.val) := by
  have hto : ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Matrix I I ℂ) ∞
      (Unitary.toUnits : Matrix.unitaryGroup I ℂ →* (Matrix I I ℂ)ˣ) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom
      (Unitary.toUnits : Matrix.unitaryGroup I ℂ →* (Matrix I I ℂ)ˣ)
      (endUnitary_toUnits_continuous_finite I)
  exact Units.contMDiff_val.comp hto

/-- Every finite-dimensional unitary matrix group has a smooth defining
matrix inclusion for a Lie group structure in its matrix topology. -/
theorem exists_endUnitary_finite_smooth_atlas (I : Type*) [Fintype I] [DecidableEq I] :
    ∃ d : ℕ, ∃ c : ChartedSpace (Fin d → ℝ) (Matrix.unitaryGroup I ℂ),
      letI := c
      LieGroup 𝓘(ℝ, Fin d → ℝ) ∞ (Matrix.unitaryGroup I ℂ) ∧
      ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Matrix I I ℂ) ∞
        (fun U : Matrix.unitaryGroup I ℂ ↦ U.val) := by
  obtain ⟨d, cF, hF, _⟩ := exists_endUnitary_standard_smooth_atlas (Fintype.card I)
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let φ := endUnitaryReindexHomeomorph e
  letI := cF
  letI : LieGroup 𝓘(ℝ, Fin d → ℝ) ∞
      (Matrix.unitaryGroup (Fin (Fintype.card I)) ℂ) := hF
  let cI : ChartedSpace (Fin d → ℝ) (Matrix.unitaryGroup I ℂ) :=
    localHomeomorphPullbackChartedSpace φ.isLocalHomeomorph
  letI := cI
  let hI : LieGroup 𝓘(ℝ, Fin d → ℝ) ∞ (Matrix.unitaryGroup I ℂ) :=
    localHomeomorphPullback_lieGroup φ.toMulEquiv.toMonoidHom φ.isLocalHomeomorph
  letI := hI
  exact ⟨d, cI, hI, endUnitary_matrix_smooth_of_lie I⟩

end ClassicalFPP.SplitSymplecticEnd
