import ClassicalFPP.SectionFourCentralOrdinaryParabolic
import ClassicalFPP.SectionFourCompactLeviCoordinateAlgebra
import ClassicalFPP.SectionFourCompactLeviCentralizer

/-! The rational compact stabilizer of the actual central real split element. -/

noncomputable section
open Matrix CategoryTheory Langlands.ClassicalAndExceptionalGroups TauCeti.GeneralLinear
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

local notation "H" => coordinateHopfAlgebra ℝ (n + n)

/-- The chosen real split element in the original full matrix coordinates. -/
def centralOriginalOrdinarySplitForm : Matrix (Fin (n + n)) (Fin (n + n)) ℝ :=
  (toSymplecticBlocks n ℝ).symm (centralRegularRealSplit s hs).val

/-- The original compact symplectic group together with the equation
that its defining matrix preserves the chosen real split form. -/
def centralOriginalOrdinaryCompactHopfIdeal : TauCeti.HopfIdeal ℝ H :=
  compactSymplecticHopfIdeal n ⊔
    bilinearStabilizerHopfIdeal (centralOriginalOrdinarySplitForm s hs)

/-- Coordinate algebra of the full compact stabilizer of the selected
real split element, including all its components. -/
abbrev centralOriginalOrdinaryCompactCoordinateAlgebra : CommHopfAlgCat ℝ :=
  CommHopfAlgCat.quotient H (centralOriginalOrdinaryCompactHopfIdeal s hs)

local notation "O" => centralOriginalOrdinaryCompactCoordinateAlgebra s hs

def centralOriginalOrdinaryCompactQuotient : H ⟶ O :=
  CommHopfAlgCat.mkQuotient H (centralOriginalOrdinaryCompactHopfIdeal s hs)

/-- Restriction of rational compact representations from the original
symplectic compact group to its full split-element stabilizer. -/
def centralOriginalOrdinaryCompactRestriction :
    compactSymplecticCoordinateAlgebra n ⟶ O :=
  CommHopfAlgCat.quotientMapOfLe H
    (le_sup_left : compactSymplecticHopfIdeal n ≤
      centralOriginalOrdinaryCompactHopfIdeal s hs)

theorem centralOriginalOrdinaryCompactRestriction_surjective :
    Function.Surjective (centralOriginalOrdinaryCompactRestriction s hs).hom := by
  intro x
  obtain ⟨y, rfl⟩ := CommHopfAlgCat.mkQuotient_surjective H
    (centralOriginalOrdinaryCompactHopfIdeal s hs) x
  exact ⟨(compactSymplecticQuotient n).hom y,
    CommHopfAlgCat.quotientMapOfLe_mk H
      (le_sup_left : compactSymplecticHopfIdeal n ≤
        centralOriginalOrdinaryCompactHopfIdeal s hs) y⟩

def centralOriginalOrdinaryGenericFullMatrix :
    Matrix (Fin (n + n)) (Fin (n + n)) O :=
  (genericMatrix ℝ (n + n)).map
    (centralOriginalOrdinaryCompactQuotient s hs).hom.toAlgHom

def centralOriginalOrdinaryGenericMatrix :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O :=
  toSymplecticBlocks n O (centralOriginalOrdinaryGenericFullMatrix s hs)

theorem centralOriginalOrdinaryGenericMatrix_restriction :
    centralOriginalOrdinaryGenericMatrix s hs =
      (compactSymplecticGenericMatrix n).map
        (centralOriginalOrdinaryCompactRestriction s hs).hom.toAlgHom := by
  ext i j
  exact (CommHopfAlgCat.quotientMapOfLe_mk H
    (le_sup_left : compactSymplecticHopfIdeal n ≤
      centralOriginalOrdinaryCompactHopfIdeal s hs)
    (genericMatrix ℝ (n + n) (finSumFinEquiv i) (finSumFinEquiv j))).symm

theorem centralOriginalOrdinaryGenericMatrix_orthogonal :
    (centralOriginalOrdinaryGenericMatrix s hs).transpose *
      centralOriginalOrdinaryGenericMatrix s hs = 1 := by
  let f := (centralOriginalOrdinaryCompactRestriction s hs).hom.toAlgHom
  have h := congrArg (fun X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n)
      (compactSymplecticCoordinateAlgebra n) ↦ X.map f)
    (compactSymplecticGenericMatrix_orthogonal n)
  have h1 : (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n)
      (compactSymplecticCoordinateAlgebra n)).map f = 1 :=
    Matrix.map_one _ (map_zero f) (map_one f)
  rw [Matrix.map_mul, Matrix.transpose_map, h1] at h
  rw [centralOriginalOrdinaryGenericMatrix_restriction]
  exact h

theorem centralOriginalOrdinaryGenericMatrix_symplectic :
    (centralOriginalOrdinaryGenericMatrix s hs).transpose *
        Matrix.J (Fin n) O * centralOriginalOrdinaryGenericMatrix s hs =
      Matrix.J (Fin n) O := by
  rw [centralOriginalOrdinaryGenericMatrix_restriction]
  apply SymplecticGroup.mem_iff'.mp
  exact SymplecticGroup.map_mem
    (SymplecticGroup.mem_iff'.mpr (compactSymplecticGenericMatrix_symplectic n))
    (centralOriginalOrdinaryCompactRestriction s hs).hom.toAlgHom

private def centralOriginalOrdinaryFromSplitForm :
    bilinearStabilizerCoordinateHopfAlgebra
      (centralOriginalOrdinarySplitForm s hs) ⟶ O :=
  CommHopfAlgCat.quotientMapOfLe H
    (le_sup_right : bilinearStabilizerHopfIdeal
      (centralOriginalOrdinarySplitForm s hs) ≤
        centralOriginalOrdinaryCompactHopfIdeal s hs)

private theorem centralOriginalOrdinaryGeneric_from_splitForm :
    centralOriginalOrdinaryGenericFullMatrix s hs =
      (bilinearStabilizerGenericMatrix
        (centralOriginalOrdinarySplitForm s hs)).map
          (centralOriginalOrdinaryFromSplitForm s hs).hom.toAlgHom := by
  ext i j
  exact (CommHopfAlgCat.quotientMapOfLe_mk H
    (le_sup_right : bilinearStabilizerHopfIdeal
      (centralOriginalOrdinarySplitForm s hs) ≤
        centralOriginalOrdinaryCompactHopfIdeal s hs)
    (genericMatrix ℝ (n + n) i j)).symm

/-- The generic rational compact matrix preserves the actual real split
form over its coordinate algebra. -/
theorem centralOriginalOrdinaryGenericFullMatrix_preserves_splitForm :
    centralOriginalOrdinaryGenericFullMatrix s hs *
        (centralOriginalOrdinarySplitForm s hs).map (algebraMap ℝ O) *
        (centralOriginalOrdinaryGenericFullMatrix s hs).transpose =
      (centralOriginalOrdinarySplitForm s hs).map (algebraMap ℝ O) := by
  let S := bilinearStabilizerCoordinateHopfAlgebra
    (centralOriginalOrdinarySplitForm s hs)
  let f := (centralOriginalOrdinaryFromSplitForm s hs).hom.toAlgHom
  have hD : ((centralOriginalOrdinarySplitForm s hs).map (algebraMap ℝ S)).map f =
      (centralOriginalOrdinarySplitForm s hs).map (algebraMap ℝ O) := by
    ext i j
    exact f.commutes (centralOriginalOrdinarySplitForm s hs i j)
  have h := congrArg (fun X : Matrix (Fin (n + n)) (Fin (n + n)) S ↦ X.map f)
    (bilinearStabilizerGenericMatrix_preserves (centralOriginalOrdinarySplitForm s hs))
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hD,
    ← centralOriginalOrdinaryGeneric_from_splitForm] at h
  exact h

/-- The rational compact stabilizer commutes with the actual split
element over its entire coordinate algebra. -/
theorem centralOriginalOrdinaryGenericMatrix_commute_split :
    Commute (centralOriginalOrdinaryGenericMatrix s hs)
      ((centralRegularRealSplit s hs).val.map (algebraMap ℝ O)) := by
  let E := toSymplecticBlocks n O
  have hform : E ((centralOriginalOrdinarySplitForm s hs).map (algebraMap ℝ O)) =
      (centralRegularRealSplit s hs).val.map (algebraMap ℝ O) := by
    change toSymplecticBlocks n O
      (((toSymplecticBlocks n ℝ).symm (centralRegularRealSplit s hs).val).map
        (algebraMap ℝ O)) = _
    rw [← toSymplecticBlocks_map]
    exact congrArg (fun X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ ↦
      X.map (algebraMap ℝ O))
        ((toSymplecticBlocks n ℝ).apply_symm_apply (centralRegularRealSplit s hs).val)
  have ht (X : Matrix (Fin (n + n)) (Fin (n + n)) O) :
      E X.transpose = (E X).transpose :=
    (Matrix.transpose_reindex _ _ _).symm
  have h := congrArg E
    (centralOriginalOrdinaryGenericFullMatrix_preserves_splitForm s hs)
  rw [map_mul, map_mul, ht, hform] at h
  exact (orthogonal_preserves_form_iff_commute _ _
    (centralOriginalOrdinaryGenericMatrix_orthogonal s hs)).mp h

end ClassicalFPP.SectionFour
