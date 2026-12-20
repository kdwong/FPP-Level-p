import ClassicalFPP.SectionFourPlaneDiscreteSeriesMatrixCovariance

/-! Covariance of the constructed plane Lie action with the actual compact adjoint. -/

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

/-- The trace-zero extension of the two-string action to the actual
complexified plane Lie algebra. -/
def planeDiscreteActualLieAction (k : ℕ) :
    (ℂ ⊗[ℝ] 𝔤₂) →ₗ⁅ℂ⁆ Module.End ℂ planeDiscreteCarrier :=
  (planeDiscreteLieAction k).comp
    (planeTracelessProjection.comp
      (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom)

private theorem planeTracelessProjection_H :
    planeTracelessProjection planeH.val = planeH := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeTracelessProjection, planeH]

private theorem planeTracelessProjection_E :
    planeTracelessProjection planeE.val = planeE := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeTracelessProjection, planeE] <;> ring_nf

private theorem planeTracelessProjection_F :
    planeTracelessProjection planeF.val = planeF := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeTracelessProjection, planeF] <;> ring_nf

/-- The actual complexified matrices corresponding to the standard
trace-zero plane triple. -/
def planeDiscreteActualH : ℂ ⊗[ℝ] 𝔤₂ :=
  (generalLinearMatrixLieEquiv (I := Fin 2)).symm planeH.val

def planeDiscreteActualE : ℂ ⊗[ℝ] 𝔤₂ :=
  (generalLinearMatrixLieEquiv (I := Fin 2)).symm planeE.val

def planeDiscreteActualF : ℂ ⊗[ℝ] 𝔤₂ :=
  (generalLinearMatrixLieEquiv (I := Fin 2)).symm planeF.val

/-- Inclusion of the actual traceless plane algebra into the complexified
Lie algebra of the full plane group. -/
def planeDiscreteActualInclusion : planeLie →ₗ[ℂ] (ℂ ⊗[ℝ] 𝔤₂) where
  toFun X := (generalLinearMatrixLieEquiv (I := Fin 2)).symm X.val
  map_add' X Y := by simp
  map_smul' c X := by simp

@[simp] theorem planeDiscreteActualInclusion_H :
    planeDiscreteActualInclusion planeH = planeDiscreteActualH := rfl

@[simp] theorem planeDiscreteActualInclusion_E :
    planeDiscreteActualInclusion planeE = planeDiscreteActualE := rfl

@[simp] theorem planeDiscreteActualInclusion_F :
    planeDiscreteActualInclusion planeF = planeDiscreteActualF := rfl

@[simp] theorem planeDiscreteActualLieAction_H (k : ℕ) :
    planeDiscreteActualLieAction k planeDiscreteActualH = planeDiscreteH k := by
  simp [planeDiscreteActualLieAction, planeDiscreteActualH,
    planeTracelessProjection_H]

@[simp] theorem planeDiscreteActualLieAction_E (k : ℕ) :
    planeDiscreteActualLieAction k planeDiscreteActualE = planeDiscreteE k := by
  simp [planeDiscreteActualLieAction, planeDiscreteActualE,
    planeTracelessProjection_E]

@[simp] theorem planeDiscreteActualLieAction_F (k : ℕ) :
    planeDiscreteActualLieAction k planeDiscreteActualF = planeDiscreteF k := by
  simp [planeDiscreteActualLieAction, planeDiscreteActualF,
    planeTracelessProjection_F]

theorem planeDiscreteCircleRotation_actualAdjoint_H (t : ℝ) :
    complexifiedGroupAdjoint (I := I₂) planeOriginalPlaneCompact.subtype
      (planeDiscreteCircleRotation t) planeDiscreteActualH =
        planeDiscreteActualH := by
  apply (generalLinearMatrixLieEquiv (I := Fin 2)).injective
  simpa [planeDiscreteActualH] using planeDiscreteCircleRotation_adjoint_H t

theorem planeDiscreteCircleRotation_actualAdjoint_E (t : ℝ) :
    complexifiedGroupAdjoint (I := I₂) planeOriginalPlaneCompact.subtype
      (planeDiscreteCircleRotation t) planeDiscreteActualE =
        circlePositiveScalar t ^ 2 • planeDiscreteActualE := by
  apply (generalLinearMatrixLieEquiv (I := Fin 2)).injective
  simpa [planeDiscreteActualE] using planeDiscreteCircleRotation_adjoint_E t

theorem planeDiscreteCircleRotation_actualAdjoint_F (t : ℝ) :
    complexifiedGroupAdjoint (I := I₂) planeOriginalPlaneCompact.subtype
      (planeDiscreteCircleRotation t) planeDiscreteActualF =
        circleNegativeScalar t ^ 2 • planeDiscreteActualF := by
  apply (generalLinearMatrixLieEquiv (I := Fin 2)).injective
  simpa [planeDiscreteActualF] using planeDiscreteCircleRotation_adjoint_F t

theorem planeOriginalPlaneReflection_actualAdjoint_H :
    complexifiedGroupAdjoint (I := I₂) planeOriginalPlaneCompact.subtype
      planeOriginalPlaneReflection planeDiscreteActualH =
        -planeDiscreteActualH := by
  apply (generalLinearMatrixLieEquiv (I := Fin 2)).injective
  simpa [planeDiscreteActualH] using planeOriginalPlaneReflection_adjoint_H

theorem planeOriginalPlaneReflection_actualAdjoint_E :
    complexifiedGroupAdjoint (I := I₂) planeOriginalPlaneCompact.subtype
      planeOriginalPlaneReflection planeDiscreteActualE =
        planeDiscreteActualF := by
  apply (generalLinearMatrixLieEquiv (I := Fin 2)).injective
  simpa [planeDiscreteActualE, planeDiscreteActualF] using
    planeOriginalPlaneReflection_adjoint_E

theorem planeOriginalPlaneReflection_actualAdjoint_F :
    complexifiedGroupAdjoint (I := I₂) planeOriginalPlaneCompact.subtype
      planeOriginalPlaneReflection planeDiscreteActualF =
        planeDiscreteActualE := by
  apply (generalLinearMatrixLieEquiv (I := Fin 2)).injective
  simpa [planeDiscreteActualE, planeDiscreteActualF] using
    planeOriginalPlaneReflection_adjoint_F

/-- The actual rotation adjoint and the two-string Cartan action are
covariant. -/
theorem planeDiscreteActualAction_circle_H
    (k : ℕ) (hk : 0 < k) (t : ℝ) :
    (planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t)).comp
        (planeDiscreteActualLieAction k planeDiscreteActualH) =
      (planeDiscreteActualLieAction k
        (complexifiedGroupAdjoint (I := I₂) planeOriginalPlaneCompact.subtype
          (planeDiscreteCircleRotation t) planeDiscreteActualH)).comp
        (planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t)) := by
  rw [planeDiscreteCircleRotation_actualAdjoint_H,
    planeDiscreteActualLieAction_H]
  exact planeDiscreteCompactAction_circle_H k hk t

/-- The actual rotation adjoint and the positive-root action are
covariant. -/
theorem planeDiscreteActualAction_circle_E
    (k : ℕ) (hk : 0 < k) (t : ℝ) :
    (planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t)).comp
        (planeDiscreteActualLieAction k planeDiscreteActualE) =
      (planeDiscreteActualLieAction k
        (complexifiedGroupAdjoint (I := I₂) planeOriginalPlaneCompact.subtype
          (planeDiscreteCircleRotation t) planeDiscreteActualE)).comp
        (planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t)) := by
  rw [planeDiscreteCircleRotation_actualAdjoint_E, map_smul,
    planeDiscreteActualLieAction_E]
  simpa only [LinearMap.smul_comp] using planeDiscreteCompactAction_circle_E k hk t

/-- The actual rotation adjoint and the negative-root action are
covariant. -/
theorem planeDiscreteActualAction_circle_F
    (k : ℕ) (hk : 0 < k) (t : ℝ) :
    (planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t)).comp
        (planeDiscreteActualLieAction k planeDiscreteActualF) =
      (planeDiscreteActualLieAction k
        (complexifiedGroupAdjoint (I := I₂) planeOriginalPlaneCompact.subtype
          (planeDiscreteCircleRotation t) planeDiscreteActualF)).comp
        (planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t)) := by
  rw [planeDiscreteCircleRotation_actualAdjoint_F, map_smul,
    planeDiscreteActualLieAction_F]
  simpa only [LinearMap.smul_comp] using planeDiscreteCompactAction_circle_F k hk t

/-- The original reflection adjoint and the two-string Cartan action are
covariant. -/
theorem planeDiscreteActualAction_reflection_H
    (k : ℕ) (hk : 0 < k) :
    (planeDiscreteCompactAction k hk planeOriginalPlaneReflection).comp
        (planeDiscreteActualLieAction k planeDiscreteActualH) =
      (planeDiscreteActualLieAction k
        (complexifiedGroupAdjoint (I := I₂) planeOriginalPlaneCompact.subtype
          planeOriginalPlaneReflection planeDiscreteActualH)).comp
        (planeDiscreteCompactAction k hk planeOriginalPlaneReflection) := by
  rw [planeOriginalPlaneReflection_actualAdjoint_H, map_neg,
    planeDiscreteActualLieAction_H]
  exact (planeDiscreteCompactAction_reflection_covariant k hk).1

/-- The original reflection adjoint and the positive-root action are
covariant. -/
theorem planeDiscreteActualAction_reflection_E
    (k : ℕ) (hk : 0 < k) :
    (planeDiscreteCompactAction k hk planeOriginalPlaneReflection).comp
        (planeDiscreteActualLieAction k planeDiscreteActualE) =
      (planeDiscreteActualLieAction k
        (complexifiedGroupAdjoint (I := I₂) planeOriginalPlaneCompact.subtype
          planeOriginalPlaneReflection planeDiscreteActualE)).comp
        (planeDiscreteCompactAction k hk planeOriginalPlaneReflection) := by
  rw [planeOriginalPlaneReflection_actualAdjoint_E,
    planeDiscreteActualLieAction_E, planeDiscreteActualLieAction_F]
  exact (planeDiscreteCompactAction_reflection_covariant k hk).2.1

/-- The original reflection adjoint and the negative-root action are
covariant. -/
theorem planeDiscreteActualAction_reflection_F
    (k : ℕ) (hk : 0 < k) :
    (planeDiscreteCompactAction k hk planeOriginalPlaneReflection).comp
        (planeDiscreteActualLieAction k planeDiscreteActualF) =
      (planeDiscreteActualLieAction k
        (complexifiedGroupAdjoint (I := I₂) planeOriginalPlaneCompact.subtype
          planeOriginalPlaneReflection planeDiscreteActualF)).comp
        (planeDiscreteCompactAction k hk planeOriginalPlaneReflection) := by
  rw [planeOriginalPlaneReflection_actualAdjoint_F,
    planeDiscreteActualLieAction_E, planeDiscreteActualLieAction_F]
  exact (planeDiscreteCompactAction_reflection_covariant k hk).2.2

/-- The constructed action is covariant with the actual rotation adjoint
on every element of the traceless plane Lie algebra. -/
theorem planeDiscreteActualAction_circle_traceless
    (k : ℕ) (hk : 0 < k) (t : ℝ) (X : planeLie) :
    (planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t)).comp
        (planeDiscreteActualLieAction k (planeDiscreteActualInclusion X)) =
      (planeDiscreteActualLieAction k
        (complexifiedGroupAdjoint (I := I₂) planeOriginalPlaneCompact.subtype
          (planeDiscreteCircleRotation t) (planeDiscreteActualInclusion X))).comp
        (planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t)) := by
  have hmem : X ∈ plane_sl2.toLieSubalgebra ℂ := by
    rw [plane_sl2_spans]
    trivial
  obtain ⟨a, b, c, hX⟩ := IsSl2Triple.mem_toLieSubalgebra_iff.mp hmem
  rw [plane_sl2.lie_e_f] at hX
  rw [hX]
  simp only [map_add, map_smul, planeDiscreteActualInclusion_E,
    planeDiscreteActualInclusion_F, planeDiscreteActualInclusion_H,
    LinearMap.comp_add, LinearMap.comp_smul]
  rw [planeDiscreteActualAction_circle_E k hk t,
    planeDiscreteActualAction_circle_F k hk t,
    planeDiscreteActualAction_circle_H k hk t]
  simp only [LinearMap.add_comp, LinearMap.smul_comp]

/-- The constructed action is covariant with the actual reflection adjoint
on every element of the traceless plane Lie algebra. -/
theorem planeDiscreteActualAction_reflection_traceless
    (k : ℕ) (hk : 0 < k) (X : planeLie) :
    (planeDiscreteCompactAction k hk planeOriginalPlaneReflection).comp
        (planeDiscreteActualLieAction k (planeDiscreteActualInclusion X)) =
      (planeDiscreteActualLieAction k
        (complexifiedGroupAdjoint (I := I₂) planeOriginalPlaneCompact.subtype
          planeOriginalPlaneReflection (planeDiscreteActualInclusion X))).comp
        (planeDiscreteCompactAction k hk planeOriginalPlaneReflection) := by
  have hmem : X ∈ plane_sl2.toLieSubalgebra ℂ := by
    rw [plane_sl2_spans]
    trivial
  obtain ⟨a, b, c, hX⟩ := IsSl2Triple.mem_toLieSubalgebra_iff.mp hmem
  rw [plane_sl2.lie_e_f] at hX
  rw [hX]
  simp only [map_add, map_smul, planeDiscreteActualInclusion_E,
    planeDiscreteActualInclusion_F, planeDiscreteActualInclusion_H,
    LinearMap.comp_add, LinearMap.comp_smul]
  rw [planeDiscreteActualAction_reflection_E k hk,
    planeDiscreteActualAction_reflection_F k hk,
    planeDiscreteActualAction_reflection_H k hk]
  simp only [LinearMap.add_comp, LinearMap.smul_comp]

end ClassicalFPP.SectionFour.RealPlane
