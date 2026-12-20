import ClassicalFPP.SectionFourPlaneDiscreteSeriesActualCovariance
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Generation of the original orthogonal plane by rotations and reflection. -/

noncomputable section

open Matrix Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped Matrix TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

/-- Every determinant-one element of the original orthogonal plane is a
standard rotation. -/
theorem planeDiscreteCircleRotation_surjective
    (g : planeOriginalPlaneCompact) (hg : g.val.val.det = 1) :
    ∃ t : ℝ, planeDiscreteCircleRotation t = g := by
  have ho : g.val.val ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
    (mem_typeAGeneralLinearOrthogonalSubgroup g.val).mp g.property
  have hs : g.val.val ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
    Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨ho, hg⟩
  obtain ⟨hd, hc, hn⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp hs
  let a := g.val.val 0 0
  let b := g.val.val 0 1
  let z : ℂ := ⟨a, b⟩
  have hnormSq : Complex.normSq z = 1 := by
    simpa [z, a, b, Complex.normSq_mk, pow_two] using hn
  have hnorm : ‖z‖ = 1 := by
    have hsq := Complex.normSq_eq_norm_sq z
    nlinarith [norm_nonneg z]
  have hz : z ≠ 0 := by
    intro h
    simp [h] at hnorm
  have hcos : Real.cos (Complex.arg z) = a := by
    rw [Complex.cos_arg hz, hnorm]
    simp [z]
  have hsin : Real.sin (Complex.arg z) = b := by
    rw [Complex.sin_arg, hnorm]
    simp [z]
  refine ⟨Complex.arg z, ?_⟩
  apply Subtype.ext
  apply Units.ext
  ext i j
  have hmatrix := planeDiscreteCircleRotation_matrix (Complex.arg z)
  have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M i j).re) hmatrix
  fin_cases i <;> fin_cases j <;>
    simp [planeDiscreteCompactMatrix_apply, sl2Rotation, hcos, hsin,
      a, b, hd, hc] at hentry ⊢ <;> exact hentry

/-- Every element of the original orthogonal plane is either a rotation
or the original coordinate reflection followed by a rotation. -/
theorem planeDiscreteCircleRotation_or_reflection
    (g : planeOriginalPlaneCompact) :
    ∃ t : ℝ, g = planeDiscreteCircleRotation t ∨
      g = planeOriginalPlaneReflection * planeDiscreteCircleRotation t := by
  let H := (GeneralLinearGroup.det.comp
    (planeOriginalPlaneCompact).subtype).ker
  rcases typeAOrthogonal_mem_kernel_or_translate (1 : Fin 2) g with hg | hg
  · have hu : (GeneralLinearGroup.det.comp
        (planeOriginalPlaneCompact).subtype) g = 1 := hg
    have hd : g.val.val.det = 1 := by
      have h := congrArg (fun u : ℝˣ => (u : ℝ)) hu
      simpa [GeneralLinearGroup.det, MonoidHom.comp_apply] using h
    obtain ⟨t, ht⟩ := planeDiscreteCircleRotation_surjective g hd
    exact ⟨t, Or.inl ht.symm⟩
  · let c := planeOriginalPlaneReflection⁻¹ * g
    have hu : (GeneralLinearGroup.det.comp
        (planeOriginalPlaneCompact).subtype) c = 1 := hg
    have hd : c.val.val.det = 1 := by
      have h := congrArg (fun u : ℝˣ => (u : ℝ)) hu
      simpa [GeneralLinearGroup.det, MonoidHom.comp_apply] using h
    obtain ⟨t, ht⟩ := planeDiscreteCircleRotation_surjective c hd
    refine ⟨t, Or.inr ?_⟩
    calc
      g = planeOriginalPlaneReflection * c := by simp [c]
      _ = planeOriginalPlaneReflection * planeDiscreteCircleRotation t := by rw [ht]

end ClassicalFPP.SectionFour.RealPlane
