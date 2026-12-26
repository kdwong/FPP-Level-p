import ClassicalFPP.SectionFiveExchangeOriginalEmbedding
import ClassicalFPP.SectionFiveExchangePlaneEmbedding
import ClassicalFPP.SectionFiveQuaternionicAdjointCompatibility
import ClassicalFPP.SymplecticSignConjugation
import Mathlib.Algebra.Ring.Action.ConjAct

/-! The compact exchange algebra in the actual original compact pair.

The negative factor retains the prescribed sign conjugation. The comparison
uses the original defining coordinates and the existing skew-adjoint matrix
equivalences. Draft awaiting its first examination.
-/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour
open scoped TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing

/-- The specified sign conjugation on the symplectic Lie algebra is
the existing change of basis for skew-adjoint matrices. -/
def exchangeSignLieEquiv (I : Type*) [Fintype I] [DecidableEq I] :
    LieAlgebra.Symplectic.sp I ℂ ≃ₗ⁅ℂ⁆ LieAlgebra.Symplectic.sp I ℂ := by
  let D := symplecticSignMatrix I ℂ
  let u : (Matrix (I ⊕ I) (I ⊕ I) ℂ)ˣ :=
    ⟨D, D, symplecticSignMatrix_square I ℂ, symplecticSignMatrix_square I ℂ⟩
  let F := MulSemiringAction.toAlgEquiv ℂ (Matrix (I ⊕ I) (I ⊕ I) ℂ)
    (ConjAct.toConjAct u)
  have ht (M : Matrix (I ⊕ I) (I ⊕ I) ℂ) : (F M).transpose = F M.transpose := by
    change (D * M * D).transpose = D * M.transpose * D
    simp only [D, Matrix.transpose_mul, symplecticSignMatrix_transpose, Matrix.mul_assoc]
  have hJ : F (Matrix.J I ℂ) = -Matrix.J I ℂ := symplecticSignMatrix_form I ℂ
  exact (skewAdjointMatricesLieSubalgebraEquivTranspose (Matrix.J I ℂ) F ht).trans
    (LieEquiv.ofEq _ _ (by
      rw [hJ]
      ext X
      simpa [LieAlgebra.Symplectic.sp, Units.smul_def] using
        mem_skewAdjointMatricesLieSubalgebra_unit_smul (-1 : ℂˣ) (Matrix.J I ℂ) X))

theorem exchangeSignLieEquiv_val (I : Type*) [Fintype I] [DecidableEq I]
    (X : LieAlgebra.Symplectic.sp I ℂ) :
    (exchangeSignLieEquiv I X).val =
      symplecticSignMatrix I ℂ * X.val * symplecticSignMatrix I ℂ := rfl

/-- The actual sign-conjugated compact action intertwines the fixed
line sign, in every rank. -/
theorem exchangeSignLieEquiv_mulVec (I : Type*) [Fintype I] [DecidableEq I]
    (X : LieAlgebra.Symplectic.sp I ℂ) (v : I ⊕ I → ℂ) :
    (symplecticSignMatrix I ℂ).mulVec ((exchangeSignLieEquiv I X).val.mulVec v) =
      X.val.mulVec ((symplecticSignMatrix I ℂ).mulVec v) := by
  rw [exchangeSignLieEquiv_val]
  have hm : symplecticSignMatrix I ℂ *
      (symplecticSignMatrix I ℂ * X.val * symplecticSignMatrix I ℂ) =
      X.val * symplecticSignMatrix I ℂ := by
    calc
      _ = (symplecticSignMatrix I ℂ * symplecticSignMatrix I ℂ) *
          X.val * symplecticSignMatrix I ℂ := by noncomm_ring
      _ = _ := by rw [symplecticSignMatrix_square, one_mul]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hm]

/-- In the original paired eigenframe, the compact line action is the
same symplectic action on the positive and negative eigencoordinates.
The unchanged residual coordinates may have any rank. -/
theorem quaternionicCompactLineEigen_action (s m : ℕ)
    (X : LieAlgebra.Symplectic.sp (Fin s) ℂ)
    (v : (Fin s ⊕ Fin s → ℂ) × (Fin m ⊕ Fin m → ℂ) × (Fin s ⊕ Fin s → ℂ)) :
    let D := quaternionicOrdinaryLineSign s
    let E := pairedSplitEigenCoordinates D (quaternionicOrdinaryLineSign_involutive s)
    E (X.val.mulVec v.1, 0, (exchangeSignLieEquiv (Fin s) X).val.mulVec v.2.2) =
      (X.val.mulVec (E v).1, 0, X.val.mulVec (E v).2.2) := by
  intro D E
  have hD (w : Fin s ⊕ Fin s → ℂ) :
      D w = (symplecticSignMatrix (Fin s) ℂ).mulVec w := by
    ext (i | i) <;> simp [D, quaternionicOrdinaryLineSign, symplecticSignMatrix,
      Matrix.fromBlocks_mulVec, Matrix.neg_mulVec]
  have hX (w : Fin s ⊕ Fin s → ℂ) :
      D ((exchangeSignLieEquiv (Fin s) X).val.mulVec w) = X.val.mulVec (D w) := by
    simpa only [hD] using exchangeSignLieEquiv_mulVec (Fin s) X w
  apply Prod.ext
  · change (1 / 2 : ℂ) • (X.val.mulVec v.1 +
        D ((exchangeSignLieEquiv (Fin s) X).val.mulVec v.2.2)) =
      X.val.mulVec ((1 / 2 : ℂ) • (v.1 + D v.2.2))
    rw [hX, Matrix.mulVec_smul, Matrix.mulVec_add]
  · refine Prod.ext rfl ?_
    change X.val.mulVec v.1 - D ((exchangeSignLieEquiv (Fin s) X).val.mulVec v.2.2) =
      X.val.mulVec (v.1 - D v.2.2)
    rw [hX, Matrix.mulVec_sub]

/-- The dual-coordinate rotation in the canonical frame converts the
compact line action into its negative transpose, by symplecticity. -/
theorem exchangeCompactDualRotation_mulVec (I : Type*) [Fintype I] [DecidableEq I]
    (X : LieAlgebra.Symplectic.sp I ℂ) (v : I ⊕ I → ℂ) :
    Sum.elim (fun i ↦ X.val.mulVec v (.inr i)) (fun i ↦ -X.val.mulVec v (.inl i)) =
      (-X.val.transpose).mulVec (Sum.elim (fun i ↦ v (.inr i)) (fun i ↦ -v (.inl i))) := by
  have hX : X.val.transpose * Matrix.J I ℂ = Matrix.J I ℂ * (-X.val) :=
    (mem_skewAdjointMatricesSubmodule (Matrix.J I ℂ) X.val).mp X.property
  have hm : (-Matrix.J I ℂ) * X.val = (-X.val.transpose) * (-Matrix.J I ℂ) := by
    simpa only [Matrix.neg_mul, Matrix.mul_neg, neg_neg] using hX.symm
  have h := congrArg (fun M : Matrix (I ⊕ I) (I ⊕ I) ℂ ↦ M.mulVec v) hm
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h
  have hR (w : I ⊕ I → ℂ) :
      (-Matrix.J I ℂ).mulVec w = Sum.elim (fun i ↦ w (.inr i)) (fun i ↦ -w (.inl i)) := by
    ext (i | i) <;>
      simp [Matrix.J, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec]
  exact (hR (X.val.mulVec v)).symm.trans
    (h.trans (congrArg (fun w : I ⊕ I → ℂ ↦ (-X.val.transpose).mulVec w) (hR v)))

/-- The same compact action in the prescribed canonical symplectic
coordinates, with zero residual action and the exact dual line action. -/
theorem quaternionicCompactLineCanonical_action (s m : ℕ)
    (X : LieAlgebra.Symplectic.sp (Fin s) ℂ)
    (v : (Fin s ⊕ Fin s → ℂ) × (Fin m ⊕ Fin m → ℂ) × (Fin s ⊕ Fin s → ℂ)) :
    let E := pairedSplitEigenCoordinates (quaternionicOrdinaryLineSign s)
      (quaternionicOrdinaryLineSign_involutive s)
    let T := quaternionicOrdinaryCanonicalTupleCoordinates s m
    T (E (X.val.mulVec v.1, 0, (exchangeSignLieEquiv (Fin s) X).val.mulVec v.2.2)) =
      (symplecticLevi (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) 0 0 X.val)).val.mulVec
        (T (E v)) := by
  intro E T
  rw [quaternionicCompactLineEigen_action]
  have hr := exchangeCompactDualRotation_mulVec (Fin s) X (E v).2.2
  dsimp only [E] at hr ⊢
  ext ((z | i) | (z | i))
  · simp [T, quaternionicOrdinaryCanonicalTupleCoordinates, symplecticLevi,
      symplecticLeviMatrix, Matrix.fromBlocks_mulVec, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_neg]
  · simp [T, quaternionicOrdinaryCanonicalTupleCoordinates, symplecticLevi,
      symplecticLeviMatrix, Matrix.fromBlocks_mulVec]
  · simp [T, quaternionicOrdinaryCanonicalTupleCoordinates, symplecticLevi,
      symplecticLeviMatrix, Matrix.fromBlocks_mulVec, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_neg]
  · simp [T, quaternionicOrdinaryCanonicalTupleCoordinates, symplecticLevi,
      symplecticLeviMatrix, Matrix.fromBlocks_mulVec, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_neg, Matrix.transpose_zero, neg_zero, Matrix.zero_mulVec,
      zero_add, add_zero, Sum.elim_inr]
    change (Sum.elim (fun j ↦ X.val.mulVec (E v).2.2 (.inr j))
      (fun j ↦ -X.val.mulVec (E v).2.2 (.inl j))) i =
        ((-X.val.transpose).mulVec (Sum.elim (fun j ↦ (E v).2.2 (.inr j))
          (fun j ↦ -(E v).2.2 (.inl j)))) i
    exact congrFun hr i

/-- The original positive compact factor on the line coordinates, with
zero action on the residual coordinates, using the established block map. -/
def quaternionicCompactLinePositiveHom (s m : ℕ) :
    LieAlgebra.Symplectic.sp (Fin s) ℂ →ₗ⁅ℂ⁆ LieAlgebra.Symplectic.sp (Fin (s + m)) ℂ :=
  (symplecticCoordinateLieEquiv (finSumFinEquiv (m := s) (n := m))).toLieHom.comp
    ((quaternionicCompactBlockLieHom (Fin s) (Fin m)).comp
      (LieHom.inl ℂ (LieAlgebra.Symplectic.sp (Fin s) ℂ)
        (LieAlgebra.Symplectic.sp (Fin m) ℂ)))

/-- The established symplectic block inclusion preserves the displayed
Cartan diagonals in arbitrary finite coordinate spaces. -/
theorem quaternionicCompactBlocks_diagonal (I J : Type*)
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (a : I → ℂ) (b : J → ℂ) :
    quaternionicCompactBlockLieHom I J ((minusculeDiagonal a).val, (minusculeDiagonal b).val) =
      (minusculeDiagonal (Sum.elim a b)).val := by
  apply Subtype.ext
  ext ((i | i) | (j | j)) ((k | k) | (l | l)) <;>
    simp [quaternionicCompactBlockLieHom, quaternionicCompactBlockCoordinates,
      Matrix.reindexAlgEquiv, Matrix.reindex_apply, minusculeDiagonal,
      symplecticLevi, symplecticLeviMatrix, Matrix.fromBlocks, Matrix.diagonal]

/-- The original compact blocks act on the original line, residual and
negative coordinates by the prescribed line action, zero, and its sign
conjugate. This includes arbitrary residual and line ranks. -/
theorem quaternionicCompactLineBlocks_action (s m : ℕ)
    (X : LieAlgebra.Symplectic.sp (Fin s) ℂ)
    (v : (Fin (s + m) ⊕ Fin s) ⊕ (Fin (s + m) ⊕ Fin s) → ℂ) :
    let Z := quaternionicCompactBlockLieHom (Fin (s + m)) (Fin s)
      (quaternionicCompactLinePositiveHom s m X, exchangeSignLieEquiv (Fin s) X)
    let c := quaternionicOrdinaryDefiningBlockCoordinates s m
    c (Z.val.mulVec v) =
      (X.val.mulVec (c v).1, 0, (exchangeSignLieEquiv (Fin s) X).val.mulVec (c v).2.2) := by
  intro Z c
  apply Prod.ext
  · ext (i | i) <;>
      simp [c, quaternionicOrdinaryDefiningBlockCoordinates_apply, Z,
        quaternionicCompactLinePositiveHom, symplecticCoordinateLieEquiv_val,
        symplecticCoordinateReindex, quaternionicCompactBlockLieHom,
        quaternionicCompactBlockCoordinates, Matrix.reindexAlgEquiv,
        Matrix.reindex_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_add, Matrix.fromBlocks]
  · refine Prod.ext ?_ ?_
    · ext (i | i) <;>
        simp [c, quaternionicOrdinaryDefiningBlockCoordinates_apply, Z,
          quaternionicCompactLinePositiveHom, symplecticCoordinateLieEquiv_val,
          symplecticCoordinateReindex, quaternionicCompactBlockLieHom,
          quaternionicCompactBlockCoordinates, Matrix.reindexAlgEquiv,
          Matrix.reindex_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Fin.sum_univ_add, Matrix.fromBlocks]
    · ext (i | i) <;>
        simp [c, quaternionicOrdinaryDefiningBlockCoordinates_apply, Z,
          quaternionicCompactBlockLieHom, quaternionicCompactBlockCoordinates,
          Matrix.reindexAlgEquiv, Matrix.reindex_apply, Matrix.mulVec,
          dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks]

/-- The original compact line inclusion is the standard symplectic
Levi inclusion in the same original canonical split frame. -/
theorem quaternionicCompactLine_canonical (s m : ℕ)
    (X : LieAlgebra.Symplectic.sp (Fin s) ℂ) :
    quaternionicOrdinaryCanonicalLieEquiv s m
      (quaternionicCompactBlockLieHom (Fin (s + m)) (Fin s)
        (quaternionicCompactLinePositiveHom s m X, exchangeSignLieEquiv (Fin s) X)) =
      symplecticLevi (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) 0 0 X.val) := by
  let Z := quaternionicCompactBlockLieHom (Fin (s + m)) (Fin s)
    (quaternionicCompactLinePositiveHom s m X, exchangeSignLieEquiv (Fin s) X)
  let c := quaternionicOrdinaryDefiningBlockCoordinates s m
  apply Subtype.ext
  apply Matrix.ext_iff_mulVec.mpr
  intro w
  obtain ⟨v, rfl⟩ := (quaternionicOrdinaryCanonicalEigenCoordinates s m).surjective w
  rw [← quaternionicOrdinaryCanonicalLieEquiv_action]
  change quaternionicOrdinaryCanonicalTupleCoordinates s m
      (pairedSplitEigenCoordinates (quaternionicOrdinaryLineSign s)
        (quaternionicOrdinaryLineSign_involutive s) (c (Z.val.mulVec v))) = _
  rw [quaternionicCompactLineBlocks_action]
  exact quaternionicCompactLineCanonical_action s m X (c v)

/-- The actual compact tangent of the line symplectic factor in the
original quaternionic compact product; the negative factor retains its
prescribed sign conjugation. -/
def quaternionicCompactLineTangent (s m : ℕ) :
    LieAlgebra.Symplectic.sp (Fin s) ℂ →ₗ⁅ℂ⁆ AlgebraicGroupLieAlgebra ℂ
      (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) :=
  (quaternionicCompactProductDefiningLieEquiv (s + m) s).symm.toLieHom.comp
    ((quaternionicCompactLinePositiveHom s m).prod (exchangeSignLieEquiv (Fin s)).toLieHom)

/-- The constructed original compact tangent has precisely the line
symplectic Levi matrix in the established original canonical frame. -/
theorem quaternionicCompactLineTangent_canonical (s m : ℕ)
    (X : LieAlgebra.Symplectic.sp (Fin s) ℂ) :
    (LieEquiv.trans (quaternionicSymplecticComplexification
        (ClassicalFPP.SectionSix.signaturePlaneSign (Fin (s + m)) (Fin s))
        (ClassicalFPP.SectionSix.signaturePlaneSign_square _ _))
      (quaternionicOrdinaryCanonicalLieEquiv s m))
        (quaternionicCompactOriginalTangentInclusion (s + m) s
          (quaternionicCompactLineTangent s m X)) =
      symplecticLevi (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) 0 0 X.val) := by
  let C := quaternionicSymplecticComplexification
    (ClassicalFPP.SectionSix.signaturePlaneSign (Fin (s + m)) (Fin s))
    (ClassicalFPP.SectionSix.signaturePlaneSign_square _ _)
  let D := quaternionicCompactProductDefiningLieEquiv (s + m) s
  change quaternionicOrdinaryCanonicalLieEquiv s m
    (C (C.symm (quaternionicCompactBlockLieHom (Fin (s + m)) (Fin s)
      (D (D.symm (quaternionicCompactLinePositiveHom s m X,
        exchangeSignLieEquiv (Fin s) X)))))) = _
  rw [C.apply_symm_apply, D.apply_symm_apply]
  exact quaternionicCompactLine_canonical s m X

/-- The complete original real split family in its prescribed canonical
symplectic frame, in every line and residual rank. -/
theorem quaternionicOriginalSplit_canonical (r t : ℕ) (d : Fin r → ℝ) :
    (LieEquiv.trans (quaternionicSymplecticComplexification
        (ClassicalFPP.SectionSix.signaturePlaneSign (Fin (r + t)) (Fin r))
        (ClassicalFPP.SectionSix.signaturePlaneSign_square _ _))
      (quaternionicOrdinaryCanonicalLieEquiv r t))
        ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement r t d) =
      (minusculeDiagonal (fun a ↦ (quaternionicOrdinaryCanonicalSplitWeights r t d a : ℂ))).val := by
  have hr : quaternionicSymplecticComplexification
      (ClassicalFPP.SectionSix.signaturePlaneSign (Fin (r + t)) (Fin r))
      (ClassicalFPP.SectionSix.signaturePlaneSign_square _ _)
      ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement r t d) =
      (quaternionicResidualSplitElement r t d).val := by
    change quaternionicSymplecticComplexificationMap _ _ = _
    rw [quaternionicSymplecticComplexificationMap_tmul, one_smul]
  apply Subtype.ext
  have hd : Matrix.diagonal (fun i ↦ (quaternionicOrdinaryCanonicalSplitEigenvalues r t d i : ℂ)) =
      (minusculeDiagonal (fun a ↦ (quaternionicOrdinaryCanonicalSplitWeights r t d a : ℂ))).val := by
    change Matrix.diagonal _ = symplecticLeviMatrix (Matrix.diagonal _)
    rw [symplecticLeviMatrix, Matrix.diagonal_transpose,
      Matrix.diagonal_neg, Matrix.fromBlocks_diagonal]
    congr 1
    funext a
    cases a <;> simp [quaternionicOrdinaryCanonicalSplitEigenvalues,
      OrdinaryInduction.splitDiagonalWeights]
  exact (congrArg (fun Y ↦ (quaternionicOrdinaryCanonicalLieEquiv r t Y).val) hr).trans
    ((quaternionicOrdinaryCanonicalLieEquiv_split r t d).trans hd)

local notation "A" => Fin 0 ⊕ ExchangeIndex
local notation "O" => Fin (2 + 0) ⊕ Fin 2
local notation "ε" => ClassicalFPP.SectionSix.signaturePlaneSign (Fin (2 + 0)) (Fin 2)
local notation "g" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "B" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (2 + 0) 2
local notation "F" => quaternionicOrdinaryCanonicalEigenCoordinates 2 0
local notation "Q" => quaternionicOrdinaryCanonicalLieEquiv 2 0
local notation "C" => quaternionicSymplecticComplexification ε (ClassicalFPP.SectionSix.signaturePlaneSign_square _ _)

private theorem compact_pair_canonical (X : exchangeLie) :
    (Q) (quaternionicCompactBlockLieHom (Fin (2 + 0)) (Fin 2)
      (X, exchangeSignLieEquiv (Fin 2) X)) =
      symplecticLevi
        (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.emptySum (Fin 0) ExchangeIndex).symm X.val) := by
  have hp : quaternionicCompactLinePositiveHom 2 0 X = X := by
    have hfin (i : Fin 2) : (finSumFinEquiv (m := 2) (n := 0)).symm i = .inl i :=
      finSumFinEquiv_symm_apply_castAdd (n := 0) i
    apply Subtype.ext
    ext (i | i) (j | j) <;>
      simp [quaternionicCompactLinePositiveHom, symplecticCoordinateLieEquiv_val,
        symplecticCoordinateReindex, quaternionicCompactBlockLieHom,
        quaternionicCompactBlockCoordinates, Matrix.reindexAlgEquiv,
        Matrix.reindex_apply, Matrix.fromBlocks, hfin]
  have hR : Matrix.fromBlocks (0 : Matrix (Fin 0) (Fin 0) ℂ) 0 0 X.val =
      Matrix.reindexAlgEquiv ℂ ℂ (Equiv.emptySum (Fin 0) ExchangeIndex).symm X.val := by
    ext (i | i) (j | j)
    · exact Fin.elim0 i
    · exact Fin.elim0 i
    · exact Fin.elim0 j
    · rfl
  simpa only [hp, hR] using quaternionicCompactLine_canonical 2 0 X

/-- The actual original compact tangent corresponding to an exchange
matrix, with the same relabelling on the positive and negative factors. -/
def exchangeOriginalCompactTangent (e : Fin 2 ≃ Fin 2) :
    exchangeLie →ₗ⁅ℂ⁆ AlgebraicGroupLieAlgebra ℂ B :=
  (quaternionicCompactProductDefiningLieEquiv (2 + 0) 2).symm.toLieHom.comp
    ((symplecticCoordinateLieEquiv e).toLieHom.prod
      ((exchangeSignLieEquiv (Fin 2)).toLieHom.comp
        (symplecticCoordinateLieEquiv e).toLieHom))

/-- The compact tangent inclusion is precisely the restriction of the
previously specified original exchange inclusion. -/
theorem exchangeOriginalCompactTangent_inclusion (e : Fin 2 ≃ Fin 2)
    (X : exchangeLie) :
    quaternionicCompactOriginalTangentInclusion (2 + 0) 2
        (exchangeOriginalCompactTangent e X) = exchangeOriginalLieHom e X.val := by
  let Y := symplecticCoordinateLieEquiv e X
  let D := quaternionicCompactProductDefiningLieEquiv (2 + 0) 2
  let b := quaternionicCompactBlockLieHom (Fin (2 + 0)) (Fin 2)
  have hD : D (exchangeOriginalCompactTangent e X) = (Y, exchangeSignLieEquiv (Fin 2) Y) :=
    D.apply_symm_apply _
  have hC : (C) (quaternionicCompactOriginalTangentInclusion (2 + 0) 2
      (exchangeOriginalCompactTangent e X)) = b (Y, exchangeSignLieEquiv (Fin 2) Y) :=
    ((C).apply_symm_apply _).trans (congrArg b hD)
  have hM : symplecticLevi
      (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.emptySum (Fin 0) ExchangeIndex).symm Y.val) =
        symplecticLevi (exchangeOriginalPositiveMatrices e X.val) := by
    congr 1
  apply ((C).trans (Q)).injective
  exact ((congrArg (Q) hC).trans ((compact_pair_canonical Y).trans hM)).trans
    (exchangeOriginalLieHom_coordinates e X.val).symm

end ClassicalFPP.SectionFive
