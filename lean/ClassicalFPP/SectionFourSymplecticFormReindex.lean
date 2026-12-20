import ClassicalFPP.SectionFourSymplecticCentralizerUnits
import Mathlib.LinearAlgebra.Matrix.Reindex

noncomputable section
open Matrix LieAlgebra ClassicalFPP.SectionSix

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem realMatrixReindex_transpose (e : ι ≃ κ) (X : Matrix ι ι ℝ) :
    Matrix.reindexAlgEquiv ℝ ℝ e X.transpose = (Matrix.reindexAlgEquiv ℝ ℝ e X).transpose := by
  ext i j
  rfl

theorem realMatrixReindex_skew_iff (e : ι ≃ κ) (D X : Matrix ι ι ℝ) :
    Matrix.reindexAlgEquiv ℝ ℝ e X ∈
      skewAdjointMatricesLieSubalgebra (Matrix.reindexAlgEquiv ℝ ℝ e D) ↔
      X ∈ skewAdjointMatricesLieSubalgebra D := by
  simp only [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change (Matrix.reindexAlgEquiv ℝ ℝ e X).transpose * Matrix.reindexAlgEquiv ℝ ℝ e D =
    Matrix.reindexAlgEquiv ℝ ℝ e D * (-(Matrix.reindexAlgEquiv ℝ ℝ e X)) ↔
      X.transpose * D = D * (-X)
  rw [← realMatrixReindex_transpose, ← map_neg, ← map_mul, ← map_mul,
    (Matrix.reindexAlgEquiv ℝ ℝ e).injective.eq_iff]

def formCentralizerReindexHom (e : ι ≃ κ) (D H : Matrix ι ι ℝ) :
    orthogonalMatrixCentralizerGroup D H →*
      orthogonalMatrixCentralizerGroup (Matrix.reindexAlgEquiv ℝ ℝ e D)
        (Matrix.reindexAlgEquiv ℝ ℝ e H) where
  toFun g := ⟨Units.map (Matrix.reindexAlgEquiv ℝ ℝ e).toAlgHom.toMonoidHom g.val, by
    change (Matrix.reindexAlgEquiv ℝ ℝ e (g.val : Matrix ι ι ℝ)).transpose *
      Matrix.reindexAlgEquiv ℝ ℝ e D * Matrix.reindexAlgEquiv ℝ ℝ e (g.val : Matrix ι ι ℝ) = _
    rw [← realMatrixReindex_transpose, ← map_mul, ← map_mul]
    exact congrArg (Matrix.reindexAlgEquiv ℝ ℝ e) g.property.1,
    g.property.2.map (Matrix.reindexAlgEquiv ℝ ℝ e).toAlgHom.toMonoidHom⟩
  map_one' := Subtype.ext (map_one (Units.map (Matrix.reindexAlgEquiv ℝ ℝ e).toAlgHom.toMonoidHom))
  map_mul' g h := Subtype.ext
    (map_mul (Units.map (Matrix.reindexAlgEquiv ℝ ℝ e).toAlgHom.toMonoidHom) g.val h.val)

theorem formCentralizerReindexHom_bijective (e : ι ≃ κ) (D H : Matrix ι ι ℝ) :
    Function.Bijective (formCentralizerReindexHom e D H) := by
  let E := Matrix.reindexAlgEquiv ℝ ℝ e
  constructor
  · intro g h he
    apply Subtype.ext
    apply Units.ext
    exact E.injective (congrArg (fun a : orthogonalMatrixCentralizerGroup (E D) (E H) ↦
      (a.val : Matrix κ κ ℝ)) he)
  · intro g
    let u := Units.map E.symm.toAlgHom.toMonoidHom g.val
    have hu : E (u : Matrix ι ι ℝ) = (g.val : Matrix κ κ ℝ) := E.apply_symm_apply _
    have hg : u ∈ orthogonalMatrixCentralizerGroup D H := by
      constructor
      · apply E.injective
        change E ((u : Matrix ι ι ℝ).transpose * D * (u : Matrix ι ι ℝ)) = E D
        rw [map_mul, map_mul, realMatrixReindex_transpose, hu]
        exact g.property.1
      · change (u : Matrix ι ι ℝ) * H = H * (u : Matrix ι ι ℝ)
        apply E.injective
        rw [map_mul, map_mul, hu]
        exact g.property.2.eq
    exact ⟨⟨u, hg⟩, Subtype.ext (Units.ext hu)⟩

def formCentralizerReindexEquiv (e : ι ≃ κ) (D H : Matrix ι ι ℝ) :
    orthogonalMatrixCentralizerGroup D H ≃*
      orthogonalMatrixCentralizerGroup (Matrix.reindexAlgEquiv ℝ ℝ e D)
        (Matrix.reindexAlgEquiv ℝ ℝ e H) :=
  MulEquiv.ofBijective (formCentralizerReindexHom e D H) (formCentralizerReindexHom_bijective e D H)

theorem formCentralizerReindexEquiv_matrix (e : ι ≃ κ) (D H : Matrix ι ι ℝ)
    (g : orthogonalMatrixCentralizerGroup D H) :
    ((formCentralizerReindexEquiv e D H g).val : Matrix κ κ ℝ) =
      Matrix.reindexAlgEquiv ℝ ℝ e (g.val : Matrix ι ι ℝ) := rfl

def formLieCentralizerReindexHom (e : ι ≃ κ) (D H : Matrix ι ι ℝ) :
    orthogonalMatrixCentralizer D H →ₗ⁅ℝ⁆
      orthogonalMatrixCentralizer (Matrix.reindexAlgEquiv ℝ ℝ e D)
        (Matrix.reindexAlgEquiv ℝ ℝ e H) where
  toFun X := ⟨Matrix.reindexAlgEquiv ℝ ℝ e X.val,
    (realMatrixReindex_skew_iff e D X.val).mpr X.property.1, by
    change Matrix.reindexAlgEquiv ℝ ℝ e H * Matrix.reindexAlgEquiv ℝ ℝ e X.val -
      Matrix.reindexAlgEquiv ℝ ℝ e X.val * Matrix.reindexAlgEquiv ℝ ℝ e H = 0
    rw [← map_mul, ← map_mul, ← map_sub]
    have hz : H * X.val - X.val * H = 0 := X.property.2
    rw [hz, map_zero]⟩
  map_add' X Y := Subtype.ext (map_add (Matrix.reindexAlgEquiv ℝ ℝ e) X.val Y.val)
  map_smul' a X := Subtype.ext (map_smul (Matrix.reindexAlgEquiv ℝ ℝ e) a X.val)
  map_lie' {X Y} := Subtype.ext ((Matrix.reindexAlgEquiv ℝ ℝ e).toAlgHom.toLieHom.map_lie X.val Y.val)

theorem formLieCentralizerReindexHom_bijective (e : ι ≃ κ) (D H : Matrix ι ι ℝ) :
    Function.Bijective (formLieCentralizerReindexHom e D H) := by
  let E := Matrix.reindexAlgEquiv ℝ ℝ e
  constructor
  · intro X Y h
    apply Subtype.ext
    exact E.injective (congrArg Subtype.val h)
  · intro Y
    let X := E.symm Y.val
    have hX : E X = Y.val := E.apply_symm_apply _
    have hx : X ∈ orthogonalMatrixCentralizer D H := by
      constructor
      · apply (realMatrixReindex_skew_iff e D X).mp
        rw [hX]
        exact Y.property.1
      · apply E.injective
        change E (H * X - X * H) = E 0
        rw [map_sub, map_mul, map_mul, hX, map_zero]
        exact Y.property.2
    exact ⟨⟨X, hx⟩, Subtype.ext hX⟩

def formLieCentralizerReindexEquiv (e : ι ≃ κ) (D H : Matrix ι ι ℝ) :
    orthogonalMatrixCentralizer D H ≃ₗ⁅ℝ⁆
      orthogonalMatrixCentralizer (Matrix.reindexAlgEquiv ℝ ℝ e D)
        (Matrix.reindexAlgEquiv ℝ ℝ e H) :=
  LieEquiv.ofBijective (formLieCentralizerReindexHom e D H)
    (formLieCentralizerReindexHom_bijective e D H)

theorem formLieCentralizerReindexEquiv_matrix (e : ι ≃ κ) (D H : Matrix ι ι ℝ)
    (X : orthogonalMatrixCentralizer D H) :
    (formLieCentralizerReindexEquiv e D H X).val = Matrix.reindexAlgEquiv ℝ ℝ e X.val := rfl

end ClassicalFPP.SectionFour
