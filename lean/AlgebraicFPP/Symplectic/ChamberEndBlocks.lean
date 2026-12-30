import AlgebraicFPP.Symplectic.ChamberBlockOrder
import ClassicalFPP.SectionFiveExchangePlaneAdjoint
import ClassicalFPP.SectionFiveQuaternionicFirstEndGeometry

/-! The commuting local and complementary compact subalgebras of the end group. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators Quaternion DirectSum Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxRecDepth 4000
set_option maxHeartbeats 980000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive.Chamber
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n m : ℕ}

abbrev endTensorPositiveBlocks (m : ℕ) (a : QuaternionicOrdinaryChamber (n + 1)) :=
  (symplecticCoordinateLieEquiv ((quaternionicFirstEndPositiveIndices n m).trans
    ((positiveChamberPermutation m) a).symm)).toLieHom.comp
      (quaternionicCompactBlockLieHom (Fin (1 + m)) (Fin n))

abbrev endTensorNegativeBlocks (a : QuaternionicOrdinaryChamber (n + 1)) :=
  (symplecticCoordinateLieEquiv ((quaternionicFirstEndNegativeIndices n).trans
    a.1.symm)).toLieHom.comp (quaternionicCompactBlockLieHom (Fin 1) (Fin n))

abbrev endTensorLocalHom (m : ℕ) (a : QuaternionicOrdinaryChamber (n + 1)) :=
  (((endTensorPositiveBlocks m) a).comp
    (LieHom.inl ℂ (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
      (LieAlgebra.Symplectic.sp (Fin n) ℂ))).prodMap
    ((endTensorNegativeBlocks a).comp
      (LieHom.inl ℂ (LieAlgebra.Symplectic.sp (Fin 1) ℂ)
        (LieAlgebra.Symplectic.sp (Fin n) ℂ)))

abbrev endTensorComplementHom (m : ℕ) (a : QuaternionicOrdinaryChamber (n + 1)) :=
  (((endTensorPositiveBlocks m) a).comp
    (LieHom.inr ℂ (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
      (LieAlgebra.Symplectic.sp (Fin n) ℂ))).prodMap
    ((endTensorNegativeBlocks a).comp
      (LieHom.inr ℂ (LieAlgebra.Symplectic.sp (Fin 1) ℂ)
        (LieAlgebra.Symplectic.sp (Fin n) ℂ)))

abbrev endTensorLocalLie (m : ℕ) (a : QuaternionicOrdinaryChamber (n + 1)) := ((endTensorLocalHom m) a).range

theorem hEndTensorPositivePermutation (a : QuaternionicOrdinaryChamber (n + 1))
    (X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ) :
    symplecticCoordinateLieEquiv ((positiveChamberPermutation m) a)
        ((endTensorPositiveBlocks m) a (X, 0)) =
      quaternionicFirstEndPositiveCompactHom n m X := by
  apply Subtype.ext
  change symplecticCoordinateReindex ((positiveChamberPermutation m) a)
      (symplecticCoordinateReindex
        ((quaternionicFirstEndPositiveIndices n m).trans ((positiveChamberPermutation m) a).symm)
        (quaternionicCompactBlockLieHom (Fin (1 + m)) (Fin n) (X, 0)).val) =
    symplecticCoordinateReindex (quaternionicFirstEndPositiveIndices n m)
      (quaternionicCompactBlockLieHom (Fin (1 + m)) (Fin n) (X, 0)).val
  ext (u | u) (v | v) <;>
    simp [symplecticCoordinateReindex, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply]

theorem hEndTensorLocalPositivePair (a : QuaternionicOrdinaryChamber (n + 1))
    (X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ) :
    (endTensorLocalHom m) a (X, 0) = ((endTensorPositiveBlocks m) a (X, 0), 0) := by
  change ((endTensorPositiveBlocks m) a (X, 0), endTensorNegativeBlocks a (0, 0)) = _
  have hz : endTensorNegativeBlocks a (0, 0) = 0 :=
    (endTensorNegativeBlocks a).map_zero
  rw [hz]
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem hFirstEndCompactPair (X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
    (Y : LieAlgebra.Symplectic.sp (Fin 1) ℂ) :
    quaternionicCompactProductDefiningLieEquiv (n + 1 + m) (n + 1)
        (quaternionicFirstEndCompactTangent n m
          ((quaternionicCompactProductDefiningLieEquiv (1 + m) 1).symm (X, Y))) =
      (quaternionicFirstEndPositiveCompactHom n m X, quaternionicFirstEndNegativeCompactHom n Y) := by
  let E := quaternionicCompactProductDefiningLieEquiv (n + 1 + m) (n + 1)
  let D := quaternionicCompactProductDefiningLieEquiv (1 + m) 1
  let L := (quaternionicFirstEndPositiveCompactHom n m).prodMap
    (quaternionicFirstEndNegativeCompactHom n)
  change E (E.symm (L (D (D.symm (X, Y))))) = L (X, Y)
  exact (E.apply_symm_apply (L (D (D.symm (X, Y))))).trans
    (congrArg L (D.apply_symm_apply (X, Y)))

theorem hEndTensorNegativePermutation (a : QuaternionicOrdinaryChamber (n + 1))
    (Y : LieAlgebra.Symplectic.sp (Fin 1) ℂ) :
    symplecticCoordinateLieEquiv a.1 (endTensorNegativeBlocks a (Y, 0)) =
      quaternionicFirstEndNegativeCompactHom n Y := by
  have cancel {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      (e : I ≃ J) (p : J ≃ J) (X : LieAlgebra.Symplectic.sp I ℂ) :
      symplecticCoordinateLieEquiv p (symplecticCoordinateLieEquiv (e.trans p.symm) X) =
        symplecticCoordinateLieEquiv e X := by
    apply Subtype.ext
    simp only [symplecticCoordinateLieEquiv_val]
    ext (u | u) (v | v) <;>
      simp [symplecticCoordinateReindex, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply]
  exact cancel (quaternionicFirstEndNegativeIndices n) a.1
    (quaternionicCompactBlockLieHom (Fin 1) (Fin n) (Y, 0))

theorem hEndTensorNegativeSign (a : QuaternionicOrdinaryChamber (n + 1))
    (Y : LieAlgebra.Symplectic.sp (Fin 1) ℂ) :
    exchangeSignLieEquiv (Fin (n + 1)) (endTensorNegativeBlocks a (Y, 0)) =
      endTensorNegativeBlocks a (exchangeSignLieEquiv (Fin 1) Y, 0) := by
  let e := (quaternionicFirstEndNegativeIndices n).trans a.1.symm
  let C := quaternionicCompactBlockCoordinates (Fin 1) (Fin n)
  have hD : symplecticCoordinateReindex e (symplecticSignMatrix (Fin 1 ⊕ Fin n) ℂ) =
      symplecticSignMatrix (Fin (n + 1)) ℂ := by
    ext (u | u) (v | v) <;>
      simp [symplecticCoordinateReindex, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
        symplecticSignMatrix, Matrix.one_apply]
  have hC : C (symplecticSignMatrix (Fin 1 ⊕ Fin n) ℂ) =
      Matrix.fromBlocks (symplecticSignMatrix (Fin 1) ℂ) 0 0 (symplecticSignMatrix (Fin n) ℂ) := by
    ext ((u | u) | (u | u)) ((v | v) | (v | v)) <;>
      simp [C, quaternionicCompactBlockCoordinates, Matrix.reindexAlgEquiv, Matrix.reindex_apply,
        symplecticSignMatrix, Matrix.one_apply]
  have hb : (exchangeSignLieEquiv (Fin 1 ⊕ Fin n)
        (quaternionicCompactBlockLieHom (Fin 1) (Fin n) (Y, 0))).val =
      (quaternionicCompactBlockLieHom (Fin 1) (Fin n) (exchangeSignLieEquiv (Fin 1) Y, 0)).val := by
    apply C.injective
    rw [exchangeSignLieEquiv_val, map_mul, map_mul, hC]
    change Matrix.fromBlocks (symplecticSignMatrix (Fin 1) ℂ) 0 0 (symplecticSignMatrix (Fin n) ℂ) *
        C (C.symm (Matrix.fromBlocks Y.val 0 0 0)) *
        Matrix.fromBlocks (symplecticSignMatrix (Fin 1) ℂ) 0 0 (symplecticSignMatrix (Fin n) ℂ) =
      C (C.symm (Matrix.fromBlocks (exchangeSignLieEquiv (Fin 1) Y).val 0 0 0))
    simp [AlgEquiv.apply_symm_apply, exchangeSignLieEquiv_val, Matrix.fromBlocks_multiply]
  apply Subtype.ext
  change (exchangeSignLieEquiv (Fin (n + 1)) (symplecticCoordinateLieEquiv e
      (quaternionicCompactBlockLieHom (Fin 1) (Fin n) (Y, 0)))).val =
    (symplecticCoordinateLieEquiv e
      (quaternionicCompactBlockLieHom (Fin 1) (Fin n) (exchangeSignLieEquiv (Fin 1) Y, 0))).val
  simpa only [exchangeSignLieEquiv_val, symplecticCoordinateLieEquiv_val, map_mul, hD] using
    congrArg (symplecticCoordinateReindex e) hb

theorem hEndTensorLocalHomInjective (a : QuaternionicOrdinaryChamber (n + 1)) :
    Function.Injective ((endTensorLocalHom m) a) := by
  intro X Y h
  have hp : (X.1, (0 : LieAlgebra.Symplectic.sp (Fin n) ℂ)) = (Y.1, 0) := ((symplecticCoordinateLieEquiv
    ((quaternionicFirstEndPositiveIndices n m).trans ((positiveChamberPermutation m) a).symm)).injective.comp
      (quaternionicCompactBlockLieHom_injective (Fin (1 + m)) (Fin n)))
        (congrArg Prod.fst h)
  have hn : (X.2, (0 : LieAlgebra.Symplectic.sp (Fin n) ℂ)) = (Y.2, 0) := ((symplecticCoordinateLieEquiv
    ((quaternionicFirstEndNegativeIndices n).trans a.1.symm)).injective.comp
      (quaternionicCompactBlockLieHom_injective (Fin 1) (Fin n)))
        (congrArg Prod.snd h)
  exact Prod.ext (Prod.mk.inj hp).1 (Prod.mk.inj hn).1

abbrev endTensorLocalEquiv (m : ℕ) (a : QuaternionicOrdinaryChamber (n + 1)) :
    (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ × LieAlgebra.Symplectic.sp (Fin 1) ℂ) ≃ₗ⁅ℂ⁆
      (endTensorLocalLie m) a :=
  LieEquiv.ofBijective ((endTensorLocalHom m) a).rangeRestrict
    ⟨(fun _ _ h ↦ hEndTensorLocalHomInjective (m := m) a (congrArg Subtype.val h)),
      ((endTensorLocalHom m) a).surjective_rangeRestrict⟩

theorem hEndTensorBlockCommutes (a : QuaternionicOrdinaryChamber (n + 1))
    (X : LieAlgebra.Symplectic.sp (Fin n) ℂ × LieAlgebra.Symplectic.sp (Fin n) ℂ)
    (Y : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ × LieAlgebra.Symplectic.sp (Fin 1) ℂ) :
    ⁅(endTensorComplementHom m) a X, (endTensorLocalHom m) a Y⁆ = 0 := by
  apply Prod.ext
  · change ⁅(endTensorPositiveBlocks m) a (0, X.1), (endTensorPositiveBlocks m) a (Y.1, 0)⁆ = 0
    rw [← LieHom.map_lie]
    have hz : ⁅((0 : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ), X.1), (Y.1, (0 : LieAlgebra.Symplectic.sp (Fin n) ℂ))⁆ =
        (0 : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ × LieAlgebra.Symplectic.sp (Fin n) ℂ) :=
      Prod.ext (zero_lie Y.1) (lie_zero X.1)
    rw [hz, map_zero]
  · change ⁅endTensorNegativeBlocks a (0, X.2), endTensorNegativeBlocks a (Y.2, 0)⁆ = 0
    rw [← LieHom.map_lie]
    have hz : ⁅((0 : LieAlgebra.Symplectic.sp (Fin 1) ℂ), X.2), (Y.2, (0 : LieAlgebra.Symplectic.sp (Fin n) ℂ))⁆ =
        (0 : LieAlgebra.Symplectic.sp (Fin 1) ℂ × LieAlgebra.Symplectic.sp (Fin n) ℂ) :=
      Prod.ext (zero_lie Y.2) (lie_zero X.2)
    rw [hz, map_zero]

theorem hEndTensorLocalHomAdjoint (a : QuaternionicOrdinaryChamber (n + 1))
    (X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ × LieAlgebra.Symplectic.sp (Fin 1) ℂ) :
    (compactSymplecticAdjoint ((endTensorLocalHom m) a X).1,
      compactSymplecticAdjoint ((endTensorLocalHom m) a X).2) =
        (endTensorLocalHom m) a (compactSymplecticAdjoint X.1, compactSymplecticAdjoint X.2) := by
  have ha {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
      (e : I ⊕ Fin n ≃ K) (Z : LieAlgebra.Symplectic.sp I ℂ) :
      compactSymplecticAdjoint (symplecticCoordinateLieEquiv e
        (quaternionicCompactBlockLieHom I (Fin n) (Z, 0))) =
      symplecticCoordinateLieEquiv e
        (quaternionicCompactBlockLieHom I (Fin n) (compactSymplecticAdjoint Z, 0)) := by
    have hz : compactSymplecticAdjoint (0 : LieAlgebra.Symplectic.sp (Fin n) ℂ) = 0 := by
      apply Subtype.ext
      exact Matrix.conjTranspose_zero
    rw [symplecticCoordinateLieEquiv_adjoint, quaternionicCompactBlockLieHom_adjoint, hz]
  exact Prod.ext
    (ha ((quaternionicFirstEndPositiveIndices n m).trans ((positiveChamberPermutation m) a).symm) X.1)
    (ha ((quaternionicFirstEndNegativeIndices n).trans a.1.symm) X.2)

abbrev endTensorLocalAdjoint (m : ℕ) (a : QuaternionicOrdinaryChamber (n + 1))
    (X : (endTensorLocalLie m) a) : (endTensorLocalLie m) a :=
  ⟨(compactSymplecticAdjoint X.val.1, compactSymplecticAdjoint X.val.2), by
    obtain ⟨Y, hY⟩ := X.property
    exact ⟨(compactSymplecticAdjoint Y.1, compactSymplecticAdjoint Y.2),
      (hEndTensorLocalHomAdjoint (m := m) a Y).symm.trans
        (congrArg (fun Z ↦ (compactSymplecticAdjoint Z.1, compactSymplecticAdjoint Z.2)) hY)⟩⟩

end ClassicalFPP.SectionFive.Chamber
