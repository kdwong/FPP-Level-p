import ClassicalFPP.SpinResidualVolumeLabels
import Mathlib.RingTheory.TensorProduct.Maps

noncomputable section

open Representation Module Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.SpinClifford

variable {I : Type} [Fintype I] [LinearOrder I]
  {X : Type*} [AddCommGroup X] [Module ℂ X]
  (F : CliffordAlgebra (form I) →ₐ[ℂ] Module.End ℂ X)

/-- A scalar ambient volume suffices; surjectivity on the enlarged module is unnecessary. -/
theorem residualVolume_eq_smul_axis_of_scalar (ho : Odd (Fintype.card I))
    (η : ℂ) (hη : volume F = η • 1) (i₀ : I) :
    residualVolume F i₀ = (residualVolumePhase i₀ * η) • axisInvolution F i₀ := by
  rw [residualVolume_eq_axis_mul_volume F ho i₀, hη, mul_smul_comm, mul_one, smul_smul]

theorem axisProjectionIntertwiner_residualVolume_of_scalar (ho : Odd (Fintype.card I))
    (η : ℂ) (hη : volume F = η • 1) (i₀ : I) (ε : ℂ) (hε : ε * ε = 1) (v : X) :
    axisProjectionIntertwiner F i₀ ε hε (residualVolume F i₀ v) =
      (residualVolumePhase i₀ * η * ε) • axisProjectionIntertwiner F i₀ ε hε v := by
  rw [residualVolume_eq_smul_axis_of_scalar F ho η hη i₀, LinearMap.smul_apply, map_smul]
  change (residualVolumePhase i₀ * η) •
      involutionProjection (axisInvolution F i₀) (axisInvolution_sq F i₀) ε hε (axisInvolution F i₀ v) =
    (residualVolumePhase i₀ * η * ε) •
      involutionProjection (axisInvolution F i₀) (axisInvolution_sq F i₀) ε hε v
  rw [involutionProjection_involution, smul_smul]

variable (W : Type*) [AddCommGroup W] [Module ℂ W]

/-- Clifford multiplication on the first factor, with an arbitrary multiplicity space. -/
def spectatorAction : CliffordAlgebra (form I) →ₐ[ℂ] Module.End ℂ (X ⊗[ℂ] W) :=
  (Module.End.rTensorAlgHom ℂ X W).comp F

omit [LinearOrder I] in
theorem coordinate_spectatorAction (i : I) :
    coordinate (spectatorAction F W) i = (coordinate F i).rTensor W := rfl

omit [LinearOrder I] in
theorem axisInvolution_spectatorAction (i₀ : I) :
    axisInvolution (spectatorAction F W) i₀ = (axisInvolution F i₀).rTensor W := by
  rw [axisInvolution, coordinate_spectatorAction, axisInvolution, LinearMap.rTensor_smul]

theorem volume_spectatorAction : volume (spectatorAction F W) = (volume F).rTensor W := rfl

theorem residualVolume_spectatorAction (i₀ : I) :
    residualVolume (spectatorAction F W) i₀ = (residualVolume F i₀).rTensor W := rfl

omit [LinearOrder I] in
theorem fullRepresentation_spectatorAction (g : compactSpin I) :
    fullRepresentation (spectatorAction F W) g = (fullRepresentation F g).rTensor W := rfl

/-- The original inducing-fibre map and every tensor multiplicity are retained in the end expression. -/
theorem fullEndTransition_spectatorAction {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    (i₀ : I) (φ : X →ₗ[ℂ] Y) (x : ℂ) :
    fullEndTransition (spectatorAction F W) i₀ (φ.rTensor W) x =
      (fullEndTransition F i₀ φ x).rTensor W := by
  rw [fullEndTransition_eq, fullEndTransition_eq, coordinate_spectatorAction,
    ← LinearMap.rTensor_comp, ← LinearMap.rTensor_smul]

variable [Nontrivial X]
  (hF : Function.Surjective (F.comp (CliffordAlgebra.even (form I)).val))

theorem spectatorAction_volume_sign :
    volume (spectatorAction F W) = ambientVolumeSign F hF • 1 := by
  rw [volume_spectatorAction, volume_eq_ambientVolumeSign F hF, LinearMap.rTensor_smul]
  simp only [Module.End.one_eq_id, LinearMap.rTensor_id]

theorem spectatorAction_residualVolume_eq_smul_axis (ho : Odd (Fintype.card I)) (i₀ : I) :
    residualVolume (spectatorAction F W) i₀ =
      residualVolumeScalar F hF i₀ • axisInvolution (spectatorAction F W) i₀ :=
  residualVolume_eq_smul_axis_of_scalar (spectatorAction F W) ho
    (ambientVolumeSign F hF) (spectatorAction_volume_sign F W hF) i₀

/-- The scalar on the original axis projection is independent of the multiplicity space. -/
theorem spectatorAxisProjection_residualVolume (ho : Odd (Fintype.card I))
    (i₀ : I) (ε : ℂ) (hε : ε * ε = 1) (v : X ⊗[ℂ] W) :
    axisProjectionIntertwiner (spectatorAction F W) i₀ ε hε
        (residualVolume (spectatorAction F W) i₀ v) =
      (residualVolumeScalar F hF i₀ * ε) •
        axisProjectionIntertwiner (spectatorAction F W) i₀ ε hε v :=
  axisProjectionIntertwiner_residualVolume_of_scalar (spectatorAction F W) ho
    (ambientVolumeSign F hF) (spectatorAction_volume_sign F W hF) i₀ ε hε v

end ClassicalFPP.SpinClifford
