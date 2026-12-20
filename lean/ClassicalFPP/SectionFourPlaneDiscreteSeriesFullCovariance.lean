import ClassicalFPP.SectionFourPlaneDiscreteSeriesCompactGeneration

/-! Covariance of the plane discrete-series candidate under the full orthogonal group. -/

noncomputable section

open Matrix Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped Matrix TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "I₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
local notation "𝔤₂" => GroupLieAlgebra I₂ (Matrix.GeneralLinearGroup (Fin 2) ℝ)

/-- The scalar matrix direction of the actual complexified plane Lie algebra. -/
def planeDiscreteActualCenter : ℂ ⊗[ℝ] 𝔤₂ :=
  (generalLinearMatrixLieEquiv (I := Fin 2)).symm 1

/-- The trace-zero extension has zero infinitesimal central character. -/
theorem planeDiscreteActualLieAction_center (k : ℕ) :
    planeDiscreteActualLieAction k planeDiscreteActualCenter = 0 := by
  have hp : planeTracelessProjection (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [planeTracelessProjection]
  simp [planeDiscreteActualLieAction, planeDiscreteActualCenter, hp]

/-- Every complexified plane Lie element is a sum of a traceless element
and a scalar matrix. -/
theorem planeDiscreteActual_traceless_center
    (Z : ℂ ⊗[ℝ] 𝔤₂) :
    ∃ (X : planeLie) (c : ℂ),
      Z = planeDiscreteActualInclusion X + c • planeDiscreteActualCenter := by
  let M := generalLinearMatrixLieEquiv (I := Fin 2) Z
  refine ⟨planeTracelessProjection M, Matrix.trace M / 2, ?_⟩
  apply (generalLinearMatrixLieEquiv (I := Fin 2)).injective
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeDiscreteActualInclusion, planeDiscreteActualCenter,
      planeTracelessProjection, Matrix.trace, Matrix.diag,
      Fin.sum_univ_succ, M] <;> ring

/-- Every orthogonal plane element fixes the scalar matrix under its
actual complexified adjoint action. -/
theorem planeDiscreteActualCenter_adjoint (g : planeOriginalPlaneCompact) :
    complexifiedGroupAdjoint (I := I₂) planeOriginalPlaneCompact.subtype
      g planeDiscreteActualCenter = planeDiscreteActualCenter := by
  apply (generalLinearMatrixLieEquiv (I := Fin 2)).injective
  change generalLinearMatrixLieEquiv
      (complexifiedGroupAdjoint (I := I₂) planeOriginalPlaneCompact.subtype
        g planeDiscreteActualCenter) =
      generalLinearMatrixLieEquiv planeDiscreteActualCenter
  rw [planeDiscreteCompact_complexifiedAdjoint]
  simp only [planeDiscreteActualCenter, LieEquiv.apply_symm_apply,
    Matrix.mul_one]
  rw [← map_mul]
  simp

private theorem planeDiscreteActualAction_covariant_of_traceless
    (k : ℕ) (hk : 0 < k) (g : planeOriginalPlaneCompact)
    (htr : ∀ X : planeLie,
      (planeDiscreteCompactAction k hk g).comp
          (planeDiscreteActualLieAction k (planeDiscreteActualInclusion X)) =
        (planeDiscreteActualLieAction k
          (complexifiedGroupAdjoint (I := I₂) planeOriginalPlaneCompact.subtype
            g (planeDiscreteActualInclusion X))).comp
          (planeDiscreteCompactAction k hk g))
    (Z : ℂ ⊗[ℝ] 𝔤₂) :
    (planeDiscreteCompactAction k hk g).comp
        (planeDiscreteActualLieAction k Z) =
      (planeDiscreteActualLieAction k
        (complexifiedGroupAdjoint (I := I₂) planeOriginalPlaneCompact.subtype
          g Z)).comp
        (planeDiscreteCompactAction k hk g) := by
  obtain ⟨X, c, rfl⟩ := planeDiscreteActual_traceless_center Z
  simp only [map_add, map_smul, planeDiscreteActualLieAction_center,
    planeDiscreteActualCenter_adjoint, smul_zero, add_zero]
  exact htr X

/-- Covariance with the actual complexified adjoint for every plane Lie
element under every standard rotation. -/
theorem planeDiscreteActualAction_circle
    (k : ℕ) (hk : 0 < k) (t : ℝ) (Z : ℂ ⊗[ℝ] 𝔤₂) :
    (planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t)).comp
        (planeDiscreteActualLieAction k Z) =
      (planeDiscreteActualLieAction k
        (complexifiedGroupAdjoint (I := I₂) planeOriginalPlaneCompact.subtype
          (planeDiscreteCircleRotation t) Z)).comp
        (planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t)) :=
  planeDiscreteActualAction_covariant_of_traceless k hk
    (planeDiscreteCircleRotation t)
    (planeDiscreteActualAction_circle_traceless k hk t) Z

/-- Covariance with the actual complexified adjoint for every plane Lie
element under the original coordinate reflection. -/
theorem planeDiscreteActualAction_reflection
    (k : ℕ) (hk : 0 < k) (Z : ℂ ⊗[ℝ] 𝔤₂) :
    (planeDiscreteCompactAction k hk planeOriginalPlaneReflection).comp
        (planeDiscreteActualLieAction k Z) =
      (planeDiscreteActualLieAction k
        (complexifiedGroupAdjoint (I := I₂) planeOriginalPlaneCompact.subtype
          planeOriginalPlaneReflection Z)).comp
        (planeDiscreteCompactAction k hk planeOriginalPlaneReflection) :=
  planeDiscreteActualAction_covariant_of_traceless k hk
    planeOriginalPlaneReflection
    (planeDiscreteActualAction_reflection_traceless k hk) Z

private theorem planeDiscreteActualAction_mul
    (k : ℕ) (hk : 0 < k)
    (g h : planeOriginalPlaneCompact)
    (hg : ∀ Z : ℂ ⊗[ℝ] 𝔤₂,
      (planeDiscreteCompactAction k hk g).comp
          (planeDiscreteActualLieAction k Z) =
        (planeDiscreteActualLieAction k
          (complexifiedGroupAdjoint (I := I₂) planeOriginalPlaneCompact.subtype
            g Z)).comp (planeDiscreteCompactAction k hk g))
    (hh : ∀ Z : ℂ ⊗[ℝ] 𝔤₂,
      (planeDiscreteCompactAction k hk h).comp
          (planeDiscreteActualLieAction k Z) =
        (planeDiscreteActualLieAction k
          (complexifiedGroupAdjoint (I := I₂) planeOriginalPlaneCompact.subtype
            h Z)).comp (planeDiscreteCompactAction k hk h))
    (Z : ℂ ⊗[ℝ] 𝔤₂) :
    (planeDiscreteCompactAction k hk (g * h)).comp
        (planeDiscreteActualLieAction k Z) =
      (planeDiscreteActualLieAction k
        (complexifiedGroupAdjoint (I := I₂) planeOriginalPlaneCompact.subtype
          (g * h) Z)).comp
        (planeDiscreteCompactAction k hk (g * h)) := by
  apply LinearMap.ext
  intro v
  have hhv := congrArg (fun T : Module.End ℂ planeDiscreteCarrier => T v) (hh Z)
  have hgv := congrArg (fun T : Module.End ℂ planeDiscreteCarrier =>
      T (planeDiscreteCompactAction k hk h v))
    (hg (complexifiedGroupAdjoint (I := I₂)
      planeOriginalPlaneCompact.subtype h Z))
  change
    planeDiscreteCompactAction k hk (g * h)
      (planeDiscreteActualLieAction k Z v) =
    planeDiscreteActualLieAction k
      (complexifiedGroupAdjoint (I := I₂) planeOriginalPlaneCompact.subtype
        (g * h) Z)
      (planeDiscreteCompactAction k hk (g * h) v)
  calc
    _ = planeDiscreteCompactAction k hk g
          (planeDiscreteCompactAction k hk h
            (planeDiscreteActualLieAction k Z v)) := by rw [map_mul]; rfl
    _ = planeDiscreteCompactAction k hk g
          (planeDiscreteActualLieAction k
            (complexifiedGroupAdjoint (I := I₂)
              planeOriginalPlaneCompact.subtype h Z)
            (planeDiscreteCompactAction k hk h v)) := by
        simpa only [LinearMap.comp_apply] using
          congrArg (planeDiscreteCompactAction k hk g) hhv
    _ = planeDiscreteActualLieAction k
          (complexifiedGroupAdjoint (I := I₂) planeOriginalPlaneCompact.subtype
            g (complexifiedGroupAdjoint (I := I₂)
              planeOriginalPlaneCompact.subtype h Z))
          (planeDiscreteCompactAction k hk g
            (planeDiscreteCompactAction k hk h v)) := by
        simpa only [LinearMap.comp_apply] using hgv
    _ = _ := by rw [map_mul, map_mul]; rfl

/-- The constructed two-string plane action satisfies actual compact
conjugation covariance for every orthogonal element and every
complexified plane Lie algebra element. -/
theorem planeDiscreteActualAction_covariant
    (k : ℕ) (hk : 0 < k)
    (g : planeOriginalPlaneCompact) (Z : ℂ ⊗[ℝ] 𝔤₂) :
    (planeDiscreteCompactAction k hk g).comp
        (planeDiscreteActualLieAction k Z) =
      (planeDiscreteActualLieAction k
        (complexifiedGroupAdjoint (I := I₂) planeOriginalPlaneCompact.subtype
          g Z)).comp (planeDiscreteCompactAction k hk g) := by
  obtain ⟨t, h | h⟩ := planeDiscreteCircleRotation_or_reflection g
  · rw [h]
    exact planeDiscreteActualAction_circle k hk t Z
  · rw [h]
    exact planeDiscreteActualAction_mul k hk
      planeOriginalPlaneReflection (planeDiscreteCircleRotation t)
      (planeDiscreteActualAction_reflection k hk)
      (planeDiscreteActualAction_circle k hk t) Z

end ClassicalFPP.SectionFour.RealPlane
