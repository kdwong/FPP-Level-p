import ClassicalFPP.SectionSixZeroCentralizer
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Algebra.Group.Units.Equiv

/-! Reindexing the orthogonal matrix centralizers by actual coordinate bijections. -/

noncomputable section
open Matrix
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance] LieRing.ofAssociativeRing

variable {J K : Type*} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

theorem realMatrixReindex_transpose (e : J ≃ K) (X : Matrix J J ℝ) :
    (Matrix.reindexAlgEquiv ℝ ℝ e X)ᵀ = Matrix.reindexAlgEquiv ℝ ℝ e Xᵀ := by
  ext i j
  rfl

theorem realMatrixReindex_skew_iff (e : J ≃ K) (D X : Matrix J J ℝ) :
    Matrix.reindexAlgEquiv ℝ ℝ e X ∈
        skewAdjointMatricesLieSubalgebra (Matrix.reindexAlgEquiv ℝ ℝ e D) ↔
      X ∈ skewAdjointMatricesLieSubalgebra D := by
  simp only [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change (Matrix.reindexAlgEquiv ℝ ℝ e X)ᵀ * Matrix.reindexAlgEquiv ℝ ℝ e D =
      Matrix.reindexAlgEquiv ℝ ℝ e D * -Matrix.reindexAlgEquiv ℝ ℝ e X ↔
      Xᵀ * D = D * (-X)
  rw [realMatrixReindex_transpose, ← map_mul, ← map_neg, ← map_mul,
    (Matrix.reindexAlgEquiv ℝ ℝ e).injective.eq_iff]

theorem realMatrixReindex_commute_iff (e : J ≃ K) (X T : Matrix J J ℝ) :
    Commute (Matrix.reindexAlgEquiv ℝ ℝ e X) (Matrix.reindexAlgEquiv ℝ ℝ e T) ↔ Commute X T := by
  change Matrix.reindexAlgEquiv ℝ ℝ e X * Matrix.reindexAlgEquiv ℝ ℝ e T =
      Matrix.reindexAlgEquiv ℝ ℝ e T * Matrix.reindexAlgEquiv ℝ ℝ e X ↔ X * T = T * X
  rw [← map_mul, ← map_mul, (Matrix.reindexAlgEquiv ℝ ℝ e).injective.eq_iff]

theorem realMatrixReindex_preserves_form_iff (e : J ≃ K) (D X : Matrix J J ℝ) :
    (Matrix.reindexAlgEquiv ℝ ℝ e X)ᵀ * Matrix.reindexAlgEquiv ℝ ℝ e D *
        Matrix.reindexAlgEquiv ℝ ℝ e X = Matrix.reindexAlgEquiv ℝ ℝ e D ↔
      Xᵀ * D * X = D := by
  rw [realMatrixReindex_transpose, ← map_mul, ← map_mul,
    (Matrix.reindexAlgEquiv ℝ ℝ e).injective.eq_iff]

theorem realMatrixReindex_centralizer_iff (e : J ≃ K) (D T X : Matrix J J ℝ) :
    Matrix.reindexAlgEquiv ℝ ℝ e X ∈ orthogonalMatrixCentralizer
        (Matrix.reindexAlgEquiv ℝ ℝ e D) (Matrix.reindexAlgEquiv ℝ ℝ e T) ↔
      X ∈ orthogonalMatrixCentralizer D T := by
  change ((Matrix.reindexAlgEquiv ℝ ℝ e X ∈
      skewAdjointMatricesLieSubalgebra (Matrix.reindexAlgEquiv ℝ ℝ e D)) ∧
      ⁅Matrix.reindexAlgEquiv ℝ ℝ e T, Matrix.reindexAlgEquiv ℝ ℝ e X⁆ = 0) ↔
    ((X ∈ skewAdjointMatricesLieSubalgebra D) ∧ ⁅T, X⁆ = 0)
  rw [realMatrixReindex_skew_iff]
  change (_ ∧ Matrix.reindexAlgEquiv ℝ ℝ e T * Matrix.reindexAlgEquiv ℝ ℝ e X -
    Matrix.reindexAlgEquiv ℝ ℝ e X * Matrix.reindexAlgEquiv ℝ ℝ e T = 0) ↔ _
  rw [← map_mul, ← map_mul, ← map_sub, ← map_zero (Matrix.reindexAlgEquiv ℝ ℝ e),
    (Matrix.reindexAlgEquiv ℝ ℝ e).injective.eq_iff]
  rfl

def orthogonalCentralizerReindexHom (e : J ≃ K) (D T : Matrix J J ℝ) :
    orthogonalMatrixCentralizer D T →ₗ⁅ℝ⁆ orthogonalMatrixCentralizer
      (Matrix.reindexAlgEquiv ℝ ℝ e D) (Matrix.reindexAlgEquiv ℝ ℝ e T) where
  toFun X := ⟨Matrix.reindexAlgEquiv ℝ ℝ e X.val,
    (realMatrixReindex_centralizer_iff e D T X.val).mpr X.property⟩
  map_add' X Y := Subtype.ext (map_add (Matrix.reindexAlgEquiv ℝ ℝ e) X.val Y.val)
  map_smul' a X := Subtype.ext (map_smul (Matrix.reindexAlgEquiv ℝ ℝ e) a X.val)
  map_lie' {X Y} := by
    apply Subtype.ext
    change Matrix.reindexAlgEquiv ℝ ℝ e (X.val * Y.val - Y.val * X.val) = _
    rw [map_sub, map_mul, map_mul]
    rfl

theorem orthogonalCentralizerReindexHom_bijective (e : J ≃ K) (D T : Matrix J J ℝ) :
    Function.Bijective (orthogonalCentralizerReindexHom e D T) := by
  constructor
  · intro X Y he
    exact Subtype.ext ((Matrix.reindexAlgEquiv ℝ ℝ e).injective (congrArg Subtype.val he))
  · intro Y
    let X := (Matrix.reindexAlgEquiv ℝ ℝ e).symm Y.val
    have hx : X ∈ orthogonalMatrixCentralizer D T := by
      apply (realMatrixReindex_centralizer_iff e D T X).mp
      rw [show Matrix.reindexAlgEquiv ℝ ℝ e X = Y.val from
        (Matrix.reindexAlgEquiv ℝ ℝ e).apply_symm_apply Y.val]
      exact Y.property
    exact ⟨⟨X, hx⟩, Subtype.ext ((Matrix.reindexAlgEquiv ℝ ℝ e).apply_symm_apply Y.val)⟩

def orthogonalCentralizerReindexEquiv (e : J ≃ K) (D T : Matrix J J ℝ) :
    orthogonalMatrixCentralizer D T ≃ₗ⁅ℝ⁆ orthogonalMatrixCentralizer
      (Matrix.reindexAlgEquiv ℝ ℝ e D) (Matrix.reindexAlgEquiv ℝ ℝ e T) :=
  LieEquiv.ofBijective (orthogonalCentralizerReindexHom e D T)
    (orthogonalCentralizerReindexHom_bijective e D T)

def orthogonalCentralizerGroupReindexHom (e : J ≃ K) (D T : Matrix J J ℝ) :
    orthogonalMatrixCentralizerGroup D T →* orthogonalMatrixCentralizerGroup
      (Matrix.reindexAlgEquiv ℝ ℝ e D) (Matrix.reindexAlgEquiv ℝ ℝ e T) where
  toFun g := ⟨Units.mapEquiv (Matrix.reindexAlgEquiv ℝ ℝ e).toMulEquiv g.val,
    (realMatrixReindex_preserves_form_iff e D (g.val : Matrix J J ℝ)).mpr g.property.1,
    (realMatrixReindex_commute_iff e (g.val : Matrix J J ℝ) T).mpr g.property.2⟩
  map_one' := Subtype.ext (map_one (Units.mapEquiv (Matrix.reindexAlgEquiv ℝ ℝ e).toMulEquiv))
  map_mul' g h := Subtype.ext (map_mul (Units.mapEquiv
    (Matrix.reindexAlgEquiv ℝ ℝ e).toMulEquiv) g.val h.val)

theorem orthogonalCentralizerGroupReindexHom_bijective (e : J ≃ K) (D T : Matrix J J ℝ) :
    Function.Bijective (orthogonalCentralizerGroupReindexHom e D T) := by
  constructor
  · intro g h he
    exact Subtype.ext ((Units.mapEquiv (Matrix.reindexAlgEquiv ℝ ℝ e).toMulEquiv).injective
      (congrArg Subtype.val he))
  · intro g
    obtain ⟨u, hu⟩ := (Units.mapEquiv (Matrix.reindexAlgEquiv ℝ ℝ e).toMulEquiv).surjective g.val
    have hval : Matrix.reindexAlgEquiv ℝ ℝ e (u : Matrix J J ℝ) = (g.val : Matrix K K ℝ) :=
      congrArg Units.val hu
    have hform : (u : Matrix J J ℝ)ᵀ * D * (u : Matrix J J ℝ) = D := by
      apply (realMatrixReindex_preserves_form_iff e D _).mp
      rw [hval]
      exact g.property.1
    have hcomm : Commute (u : Matrix J J ℝ) T := by
      apply (realMatrixReindex_commute_iff e _ T).mp
      rw [hval]
      exact g.property.2
    exact ⟨⟨u, hform, hcomm⟩, Subtype.ext hu⟩

def orthogonalCentralizerGroupReindexEquiv (e : J ≃ K) (D T : Matrix J J ℝ) :
    orthogonalMatrixCentralizerGroup D T ≃* orthogonalMatrixCentralizerGroup
      (Matrix.reindexAlgEquiv ℝ ℝ e D) (Matrix.reindexAlgEquiv ℝ ℝ e T) :=
  MulEquiv.ofBijective (orthogonalCentralizerGroupReindexHom e D T)
    (orthogonalCentralizerGroupReindexHom_bijective e D T)

end ClassicalFPP.SectionSix
