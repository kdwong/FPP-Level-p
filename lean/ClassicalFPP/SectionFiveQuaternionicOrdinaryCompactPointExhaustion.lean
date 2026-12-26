import ClassicalFPP.SectionFiveQuaternionicOrdinaryCompactProductRange
import ClassicalFPP.SectionFiveQuaternionicOrdinaryRegularCoordinates
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCompactCentralizer
import ClassicalFPP.SectionFiveQuaternionicCompactFactorPoints
import ClassicalFPP.SectionFiveQuaternionicProductCoordinateExt

/-! Every algebra-valued point of the ACTUAL compact centralizer is the prescribed product point. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

variable (s m : ℕ) (R : Type) [CommRing R] [Algebra ℂ R] [Algebra ℝ R] [IsScalarTower ℝ ℂ R]
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "hε" => signaturePlaneSign_square (Fin (s + m)) (Fin s)
local notation "d" => quaternionicResidualRegularParameters s
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "A" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "r" => (quaternionicLieCentralizerRestriction (s + m) s H).hom
local notation "Idx" => (Fin (s + m) ⊕ Fin s) ⊕ (Fin (s + m) ⊕ Fin s)
private local instance : CommRing A := inferInstance
private local instance : Algebra ℂ A := inferInstance
private local instance : Module ℂ A := Algebra.toModule
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) := isKilling_complexification

private theorem compact_coordinates
    (P : Matrix (Fin (s + m) ⊕ Fin (s + m)) (Fin (s + m) ⊕ Fin (s + m)) R)
    (N : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) R) :
    quaternionicOrdinarySplitMatrixCoordinates s m R
      ((quaternionicCompactBlockCoordinatesRing (Fin (s + m)) (Fin s) R).symm
        (Matrix.fromBlocks P 0 0 N)) =
      Matrix.fromBlocks
        (quaternionicCompactBlockCoordinatesRing (Fin s) (Fin m) R
          (symplecticCoordinateReindex finSumFinEquiv.symm P)) 0 0 N := by
  ext (((i | i) | (z | z)) | (i | i)) (((j | j) | (w | w)) | (j | j)) <;>
    simp [quaternionicOrdinarySplitMatrixCoordinates, quaternionicOrdinarySplitIndices,
      quaternionicCompactBlockCoordinatesRing, symplecticCoordinateReindex,
      Matrix.reindexAlgEquiv, Matrix.reindex_apply, Matrix.fromBlocks]

private theorem split_matrix_map :
    quaternionicOrdinarySplitMatrixCoordinates s m R
      ((quaternionicResidualSplitElement s m d).val.val.map (algebraMap ℂ R)) =
      pairedWeightedSplitBlock (Z := Fin m ⊕ Fin m)
        (symplecticLineWeightMatrix (fun i ↦ algebraMap ℝ R (d i))) (symplecticSignMatrix (Fin s) R) := by
  change (quaternionicOrdinarySplitMatrixCoordinates s m ℂ
    (quaternionicResidualSplitElement s m d).val.val).map (algebraMap ℂ R) = _
  rw [quaternionicResidualSplitElement_paired_blocks]
  have hW : (symplecticLineWeightMatrix (fun i ↦ (d i : ℂ))).map (algebraMap ℂ R) =
      symplecticLineWeightMatrix (fun i ↦ algebraMap ℝ R (d i)) := by
    ext (i | i) (j | j) <;> by_cases hij : i = j <;>
      simp [symplecticLineWeightMatrix, Matrix.diagonal_apply, hij,
        IsScalarTower.algebraMap_apply ℝ ℂ R]
  have hD : (symplecticSignMatrix (Fin s) ℂ).map (algebraMap ℂ R) = symplecticSignMatrix (Fin s) R := by
    ext (i | i) (j | j) <;> by_cases hij : i = j <;>
      simp [symplecticSignMatrix, Matrix.fromBlocks, Matrix.one_apply, hij]
  simp only [pairedWeightedSplitBlock, Matrix.fromBlocks_map, Matrix.fromRows_map, Matrix.fromCols_map,
    Matrix.map_zero _ (map_zero (algebraMap ℂ R)), Matrix.map_mul, hW, hD]

private theorem point_commutes (p : B →ₐ[ℂ] R) :
    Commute ((quaternionicCompactProductMatrix (s + m) s).map (p.comp (r).toAlgHom))
      ((quaternionicResidualSplitElement s m d).val.val.map (algebraMap ℂ R)) := by
  let f : A →ₐ[ℂ] R := p.comp (r).toAlgHom
  have hk : (quaternionicLieCentralizerHopfIdeal (s + m) s H).toIdeal ≤ RingHom.ker f.toRingHom := by
    intro a ha
    change p ((r).toAlgHom a) = 0
    have hz : (r).toAlgHom a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    rw [hz, map_zero]
  have hH : ((quaternionicSymplecticComplexification ε hε) H).val =
      (quaternionicResidualSplitElement s m d).val.val := by
    change (quaternionicSymplecticComplexificationMap ε H).val = _
    rw [quaternionicSymplecticComplexificationMap_tmul]
    simp
  rw [quaternionicLieCentralizerHopfIdeal_toIdeal] at hk
  have hc := (matrixCentralizerIdeal_le_ker_iff _ _ f).mp hk
  rwa [hH] at hc

/-- The prescribed factors exhaust the ACTUAL original compact inducing group
on points with values in every complex algebra, including nonreduced algebras. -/
theorem quaternionicResidualOrdinaryCompactPoint_exhaustion (p : B →ₐ[ℂ] R) :
    ∃ g : (Fin s → Matrix.symplecticGroup (Fin 1) R) × Matrix.symplecticGroup (Fin m) R,
      p.comp (r).toAlgHom = quaternionicCompactProductComplexEval (s + m) s
        (quaternionicOrdinaryCompactProductHom s m R g).1
        (quaternionicOrdinaryCompactProductHom s m R g).2 := by
  let f : A →ₐ[ℂ] R := p.comp (r).toAlgHom
  let P := quaternionicCompactLeftPoint (s + m) s f
  let N := quaternionicCompactRightPoint (s + m) s f
  let E := quaternionicCompactBlockCoordinatesRing (Fin (s + m)) (Fin s) R
  have hc := point_commutes s m R p
  have hf : (quaternionicCompactProductMatrix (s + m) s).map f =
      E.symm (Matrix.fromBlocks P.val 0 0 N.val) :=
    E.eq_symm_apply.mpr (quaternionicCompactProductMatrix_factor_points (s + m) s f)
  have he := congrArg (quaternionicOrdinarySplitMatrixCoordinates s m R) hc.eq
  simp only [map_mul] at he
  rw [hf, compact_coordinates, split_matrix_map] at he
  have hcomm : Commute
      (Matrix.fromBlocks (quaternionicCompactBlockCoordinatesRing (Fin s) (Fin m) R
        ((symplecticReindex (S := R) finSumFinEquiv).symm P).val) 0 0 N.val)
      (pairedWeightedSplitBlock (Z := Fin m ⊕ Fin m)
        (symplecticLineWeightMatrix (fun i ↦ algebraMap ℝ R (d i)))
        (symplecticSignMatrix (Fin s) R)) := he
  obtain ⟨g, hg⟩ := quaternionicOrdinaryCompactProductHom_range s m R d
    (fun i ↦ ne_of_gt (quaternionicResidualRegularParameters_positive s i))
    (quaternionicResidualRegularParameters_square_injective s) P N hcomm
  refine ⟨g, ?_⟩
  apply quaternionicCompactProductCoordinate_ext (s + m) s
  apply E.injective
  rw [quaternionicCompactProductMatrix_factor_points, quaternionicCompactProductComplexEval_blocks, hg]

end ClassicalFPP.SectionFive
