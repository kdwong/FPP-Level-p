import ClassicalFPP.SectionFiveQuaternionicOrdinaryCompactEvaluation
import ClassicalFPP.SectionFiveQuaternionicOrdinarySymmetricPoints
import ClassicalFPP.SectionFourPairCoordinateTransport

/-! The actual defining and symmetric line actions of the prescribed compact product. -/

noncomputable section
open Matrix ClassicalFPP.SectionFour ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

/-- Multiplication by a rank-one symplectic matrix in the ordered two
complex coordinates. -/
def symplecticLinePairAction
    (A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) : Module.End ℂ (ℂ × ℂ) :=
  (A (.inl 0) (.inl 0) • LinearMap.fst ℂ ℂ ℂ +
    A (.inl 0) (.inr 0) • LinearMap.snd ℂ ℂ ℂ).prod
  (A (.inr 0) (.inl 0) • LinearMap.fst ℂ ℂ ℂ +
    A (.inr 0) (.inr 0) • LinearMap.snd ℂ ℂ ℂ)

variable (s m : ℕ)
local notation "d" => quaternionicResidualRegularParameters s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "Idx" => (Fin (s + m) ⊕ Fin s) ⊕ (Fin (s + m) ⊕ Fin s)

private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance

variable (g : (Fin s → Matrix.symplecticGroup (Fin 1) ℂ) × Matrix.symplecticGroup (Fin m) ℂ)
local notation "p" => quaternionicOrdinaryCompactProductEval s m d g
local notation "A" => quaternionicOrdinaryCompactProductMatrix s m ℂ g

private theorem defining_point_action (v : Idx → ℂ) :
    atPoint
      ((p).comp (quaternionicLieCentralizerRestriction (s + m) s H).hom.toAlgHom)
      (quaternionicCompactProductDefining (s + m) s) v = (A).mulVec v := by
  let q := (p).comp (quaternionicLieCentralizerRestriction (s + m) s H).hom.toAlgHom
  have h := rationalDefiningPointMatrix_eq
    (quaternionicCompactProductDefining (s + m) s) (WithConv.toConv q)
  rw [quaternionicCompactProductDefining_coefficients,
    quaternionicOrdinaryCompactProductEval_matrix] at h
  change LinearMap.toMatrix' (atPoint q (quaternionicCompactProductDefining (s + m) s)) = A at h
  exact (LinearMap.toMatrix'_mulVec _ v).symm.trans (congrArg (fun M ↦ M.mulVec v) h)

private theorem product_matrix_line (i : Fin s) (z : ℂ × ℂ) :
    ((A).mulVec (quaternionicResidualSplitVector s m i z)
        (.inl (.inl (i.castAdd m))),
     (A).mulVec (quaternionicResidualSplitVector s m i z)
        (.inr (.inl (i.castAdd m)))) = symplecticLinePairAction (g.1 i).val z := by
  have he := quaternionicOrdinaryCompactProductMatrix_coordinates s m ℂ g
  have entry (r c) := congrFun (congrFun he r) c
  have h00 := entry (.inl (.inl (.inl i))) (.inl (.inl (.inl i)))
  have h01 := entry (.inl (.inl (.inl i))) (.inl (.inl (.inr i)))
  have h10 := entry (.inl (.inl (.inr i))) (.inl (.inl (.inl i)))
  have h11 := entry (.inl (.inl (.inr i))) (.inl (.inl (.inr i)))
  have hz00 := entry (.inl (.inl (.inl i))) (.inr (.inl i))
  have hz01 := entry (.inl (.inl (.inl i))) (.inr (.inr i))
  have hz10 := entry (.inl (.inl (.inr i))) (.inr (.inl i))
  have hz11 := entry (.inl (.inl (.inr i))) (.inr (.inr i))
  simp [quaternionicOrdinarySplitMatrixCoordinates, quaternionicOrdinarySplitIndices,
    Matrix.reindexAlgEquiv, Matrix.reindex_apply, pairedCompactBlock,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
    symplecticLineProduct, symplecticLineProductMatrix, Matrix.coe_reindexRingEquiv,
    symplecticLineIndices, Matrix.blockDiagonal_apply, if_pos rfl] at h00 h01 h10 h11 hz00 hz01 hz10 hz11
  apply Prod.ext <;>
    simp [quaternionicResidualSplitVector, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Pi.single_apply, mul_ite, h00, h01, h10, h11, hz00, hz01, hz10, hz11,
      symplecticLinePairAction]

variable (i : Fin s)
local notation "U" => quaternionicResidualOrdinaryFibreDefiningModule s m d (d i)
local notation "X" => quaternionicResidualOrdinaryLeviDefiningModule s m d
local notation "E" => quaternionicResidualRegularFibreCoordinates s m i

/-- On the actual defining line, the prescribed product acts by exactly
its corresponding rank-one symplectic matrix. -/
theorem quaternionicResidualRegularFibreCoordinates_atProductPoint (v : (U).V) :
    (E) (atPoint p (U).coaction v) = symplecticLinePairAction (g.1 i).val ((E) v) := by
  let S := PairModule.centralActionEigenspace X
    (quaternionicResidualOrdinaryLeviSplitElement s m d)
    (quaternionicResidualOrdinaryLeviSplitElement_central s m d)
    (quaternionicResidualOrdinaryLeviSplitElement_fixed s m d) (d i : ℂ)
  have hn := atPoint_natural p S.inclusion S.inclusion_intertwines.2.symm v
  have hv : v.val = quaternionicResidualSplitVector s m i ((E) v) := by
    exact (congrArg (fun w : (U).V ↦ w.val) ((E).symm_apply_apply v)).symm
  have hc : (atPoint p (U).coaction v).val = (A).mulVec v.val := by
    change _ = _ at hn
    have hq : atPoint p (X).coaction v.val =
        atPoint ((p).comp (quaternionicLieCentralizerRestriction (s + m) s H).hom.toAlgHom)
          (quaternionicCompactProductDefining (s + m) s) v.val :=
      pairCoordinate_corestrict_atPoint
        (quaternionicLieCentralizerRestriction (s + m) s H).hom
        (quaternionicCompactProductDefining (s + m) s) p v.val
    exact hn.symm.trans (hq.trans (defining_point_action s m g v.val))
  have he := quaternionicResidualOrdinaryFibreCoordinates_apply s m d i
    (ne_of_gt (quaternionicResidualRegularParameters_positive s i))
    (quaternionicResidualRegularParameters_square_injective s) (atPoint p (U).coaction v)
  exact he.trans ((congrArg
    (fun w : Idx → ℂ ↦ (w (.inl (.inl (i.castAdd m))), w (.inr (.inl (i.castAdd m)))))
    hc).trans ((congrArg (fun w ↦
      ((A).mulVec w (.inl (.inl (i.castAdd m))),
        (A).mulVec w (.inr (.inl (i.castAdd m))))) hv).trans
          (product_matrix_line s m g i ((E) v))))

end ClassicalFPP.SectionFive
