import ClassicalFPP.SectionFourSymplecticLeviBlocks
import ClassicalFPP.SectionSixZeroCentralizer

noncomputable section
open Matrix LieAlgebra ClassicalFPP.SectionSix

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix (I ⊕ I) (I ⊕ I) ℝ
local notation "spR" => LieAlgebra.Symplectic.sp I ℝ

def symplecticFormUnitsHom : Matrix.symplecticGroup I ℝ →*
    starFormPreservingUnits (Matrix.J I ℝ) where
  toFun g := ⟨((Matrix.symplecticGroup I ℝ).subtype.toHomUnits) g, by
    change g.val.transpose * Matrix.J I ℝ * g.val = Matrix.J I ℝ
    exact SymplecticGroup.mem_iff'.mp g.property⟩
  map_one' := Subtype.ext (map_one ((Matrix.symplecticGroup I ℝ).subtype.toHomUnits))
  map_mul' g h := Subtype.ext (map_mul ((Matrix.symplecticGroup I ℝ).subtype.toHomUnits) g h)

theorem symplecticFormUnitsHom_bijective : Function.Bijective (symplecticFormUnitsHom (I := I)) := by
  constructor
  · intro g h he
    apply Subtype.ext
    exact congrArg (fun a : starFormPreservingUnits (Matrix.J I ℝ) ↦ (a.val : M)) he
  · intro g
    have hg : (g.val : M) ∈ Matrix.symplecticGroup I ℝ := by
      apply SymplecticGroup.mem_iff'.mpr
      exact g.property
    exact ⟨⟨(g.val : M), hg⟩, Subtype.ext (Units.ext rfl)⟩

/-- The actual original symplectic group and the unit group preserving
its alternating form have the same original defining matrices. -/
def symplecticFormUnitsEquiv : Matrix.symplecticGroup I ℝ ≃*
    starFormPreservingUnits (Matrix.J I ℝ) :=
  MulEquiv.ofBijective symplecticFormUnitsHom symplecticFormUnitsHom_bijective

theorem symplecticFormUnitsEquiv_matrix (g : Matrix.symplecticGroup I ℝ) :
    ((symplecticFormUnitsEquiv g).val : M) = g.val := rfl

def symplecticCentralizerUnitsHom (H : M) : symplecticMatrixCentralizerGroup H →*
    orthogonalMatrixCentralizerGroup (Matrix.J I ℝ) H where
  toFun g := ⟨((Matrix.symplecticGroup I ℝ).subtype.toHomUnits) g.val,
    (symplecticFormUnitsHom g.val).property, g.property⟩
  map_one' := Subtype.ext (map_one ((Matrix.symplecticGroup I ℝ).subtype.toHomUnits))
  map_mul' g h := Subtype.ext
    (map_mul ((Matrix.symplecticGroup I ℝ).subtype.toHomUnits) g.val h.val)

theorem symplecticCentralizerUnitsHom_bijective (H : M) :
    Function.Bijective (symplecticCentralizerUnitsHom H) := by
  constructor
  · intro g h he
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun a : orthogonalMatrixCentralizerGroup (Matrix.J I ℝ) H ↦ (a.val : M)) he
  · intro g
    have hg : (g.val : M) ∈ Matrix.symplecticGroup I ℝ :=
      SymplecticGroup.mem_iff'.mpr g.property.1
    exact ⟨⟨⟨(g.val : M), hg⟩, g.property.2⟩, Subtype.ext (Units.ext rfl)⟩

def symplecticCentralizerUnitsEquiv (H : M) : symplecticMatrixCentralizerGroup H ≃*
    orthogonalMatrixCentralizerGroup (Matrix.J I ℝ) H :=
  MulEquiv.ofBijective (symplecticCentralizerUnitsHom H) (symplecticCentralizerUnitsHom_bijective H)

theorem symplecticCentralizerUnitsEquiv_matrix (H : M) (g : symplecticMatrixCentralizerGroup H) :
    ((symplecticCentralizerUnitsEquiv H g).val : M) = g.val.val := rfl

abbrev originalSymplecticLieCentralizer (H : M) : LieSubalgebra ℝ spR :=
  (realMatrixCentralizer H).comap (spR).incl

/-- The Lie centralizer is identified without changing its original
symplectic matrix or its ambient real symplectic Lie algebra. -/
def symplecticLieCentralizerFormEquiv (H : M) : originalSymplecticLieCentralizer H ≃ₗ⁅ℝ⁆
    orthogonalMatrixCentralizer (Matrix.J I ℝ) H where
  toFun X := ⟨X.val.val, X.val.property, X.property⟩
  invFun X := ⟨⟨X.val, X.property.1⟩, X.property.2⟩
  left_inv X := rfl
  right_inv X := rfl
  map_add' X Y := rfl
  map_smul' a X := rfl
  map_lie' {X Y} := rfl

theorem symplecticLieCentralizerFormEquiv_matrix (H : M)
    (X : originalSymplecticLieCentralizer H) :
    (symplecticLieCentralizerFormEquiv H X).val = X.val.val := rfl

end ClassicalFPP.SectionFour
