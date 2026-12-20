import ClassicalFPP.SectionFourPlaneSource
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RepresentationTheory.Basic

/-! The original special orthogonal action on the traceless symmetric matrices. -/

noncomputable section
open scoped Matrix

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

abbrev planeCompactGroup := ↥(Matrix.specialOrthogonalGroup (Fin 3) ℝ)

def planeCompactMatrix : planeCompactGroup →* Mat :=
  ((algebraMap ℝ ℂ).mapMatrix.toMonoidHom).comp
    (Matrix.specialOrthogonalGroup (Fin 3) ℝ).subtype

@[simp] theorem planeCompactMatrix_apply (g : planeCompactGroup) (a b : Fin 3) :
    planeCompactMatrix g a b = (g.val a b : ℂ) := rfl

theorem planeCompactMatrix_transpose_mul (g : planeCompactGroup) :
    (planeCompactMatrix g).transpose * planeCompactMatrix g = 1 := by
  have hg := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp
    ((Matrix.mem_specialOrthogonalGroup_iff.mp g.property).1)
  have he := congrArg (algebraMap ℝ ℂ).mapMatrix hg
  change ((g.val.map (algebraMap ℝ ℂ)).transpose * g.val.map (algebraMap ℝ ℂ)) = 1
  simpa only [map_mul, map_one, RingHom.mapMatrix_apply, Matrix.transpose_map] using he

theorem planeCompactMatrix_mul_transpose (g : planeCompactGroup) :
    planeCompactMatrix g * (planeCompactMatrix g).transpose = 1 := by
  have hg := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp
    ((Matrix.mem_specialOrthogonalGroup_iff.mp g.property).1)
  have he := congrArg (algebraMap ℝ ℂ).mapMatrix hg
  change (g.val.map (algebraMap ℝ ℂ) * (g.val.map (algebraMap ℝ ℂ)).transpose) = 1
  simpa only [map_mul, map_one, RingHom.mapMatrix_apply, Matrix.transpose_map] using he

def planeMatrixRepresentation : Representation ℂ planeCompactGroup Mat where
  toFun g :=
    { toFun Y := planeCompactMatrix g * Y * (planeCompactMatrix g).transpose
      map_add' Y Z := by simp [mul_add, add_mul]
      map_smul' c Y := by simp }
  map_one' := by
    apply LinearMap.ext
    intro Y
    simp
  map_mul' g h := by
    apply LinearMap.ext
    intro Y
    change planeCompactMatrix (g * h) * Y * (planeCompactMatrix (g * h)).transpose =
      planeCompactMatrix g * (planeCompactMatrix h * Y * (planeCompactMatrix h).transpose) *
        (planeCompactMatrix g).transpose
    rw [map_mul, Matrix.transpose_mul]
    noncomm_ring

theorem planeCompact_preserves_source (g : planeCompactGroup) (Y : symmetricTracefree) :
    planeCompactMatrix g * Y.val * (planeCompactMatrix g).transpose ∈ symmetricTracefree := by
  constructor
  · change (planeCompactMatrix g * Y.val * (planeCompactMatrix g).transpose).transpose = _
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Y.property.1.eq]
    rw [Matrix.mul_assoc]
  · change Matrix.trace (planeCompactMatrix g * Y.val * (planeCompactMatrix g).transpose) = 0
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, planeCompactMatrix_transpose_mul,
      one_mul, Y.property.2]

def planeSourceRepresentation : Representation ℂ planeCompactGroup symmetricTracefree where
  toFun g :=
    { toFun Y := ⟨planeCompactMatrix g * Y.val * (planeCompactMatrix g).transpose,
        planeCompact_preserves_source g Y⟩
      map_add' Y Z := by apply Subtype.ext; simp [mul_add, add_mul]
      map_smul' c Y := by apply Subtype.ext; simp }
  map_one' := by
    apply LinearMap.ext
    intro Y
    apply Subtype.ext
    change planeCompactMatrix 1 * Y.val * (planeCompactMatrix 1).transpose = Y.val
    simp
  map_mul' g h := by
    apply LinearMap.ext
    intro Y
    apply Subtype.ext
    change planeCompactMatrix (g * h) * Y.val * (planeCompactMatrix (g * h)).transpose =
      planeCompactMatrix g * (planeCompactMatrix h * Y.val * (planeCompactMatrix h).transpose) *
        (planeCompactMatrix g).transpose
    rw [map_mul, Matrix.transpose_mul]
    noncomm_ring

@[simp] theorem planeSourceRepresentation_val (g : planeCompactGroup) (Y : symmetricTracefree) :
    (planeSourceRepresentation g Y).val =
      planeCompactMatrix g * Y.val * (planeCompactMatrix g).transpose := rfl

theorem planeSource_inclusion_intertwines (g : planeCompactGroup) (Y : symmetricTracefree) :
    (planeSourceRepresentation g Y).val = planeMatrixRepresentation g Y.val := rfl

private theorem reflectionMatrix_transpose (𝕜 : Type*) [Ring 𝕜] :
    ( !![1, 0, 0; 0, -1, 0; 0, 0, -1] : Matrix (Fin 3) (Fin 3) 𝕜).transpose =
      !![1, 0, 0; 0, -1, 0; 0, 0, -1] := by
  ext a b
  fin_cases a <;> fin_cases b <;> rfl

def planeCompactReflection : planeCompactGroup :=
  ⟨!![1, 0, 0; 0, -1, 0; 0, 0, -1], by
    apply Matrix.mem_specialOrthogonalGroup_iff.mpr
    constructor
    · apply (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr
      rw [reflectionMatrix_transpose]
      simp only [Matrix.mul_fin_three]
      ext a b
      fin_cases a <;> fin_cases b <;> norm_num
    · have hd : ( !![1, 0, 0; 0, -1, 0; 0, 0, -1] : Matrix (Fin 3) (Fin 3) ℝ) =
          Matrix.diagonal ![1, -1, -1] := by
        ext a b
        fin_cases a <;> fin_cases b <;> norm_num [Matrix.diagonal_apply]
      rw [hd, Matrix.det_diagonal]
      norm_num [Fin.prod_univ_succ]⟩

theorem planeCompactReflection_matrix :
    planeCompactMatrix planeCompactReflection = !![1, 0, 0; 0, -1, 0; 0, 0, -1] := by
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [planeCompactMatrix_apply, planeCompactReflection]

theorem planeCompactReflection_active (Y : symmetricTracefree) :
    activeCoordinate (planeSourceRepresentation planeCompactReflection Y) = activeCoordinate Y := by
  change (planeCompactMatrix planeCompactReflection * Y.val *
    (planeCompactMatrix planeCompactReflection).transpose) 2 2 = Y.val 2 2
  rw [planeCompactReflection_matrix]
  rw [reflectionMatrix_transpose]
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]

theorem planeCompactReflection_cartan :
    planeCompactMatrix planeCompactReflection * cartanH.val *
      (planeCompactMatrix planeCompactReflection).transpose = -cartanH.val := by
  rw [planeCompactReflection_matrix, cartanH_matrix]
  rw [reflectionMatrix_transpose]
  simp only [Matrix.mul_fin_three]
  ext a b
  fin_cases a <;> fin_cases b <;> simp

end ClassicalFPP.SectionFour.RealPlane
