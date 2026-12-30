import AlgebraicFPP.Symplectic.ChamberEndBlocks
import AlgebraicFPP.Symplectic.ChamberJointHighest

/-! Coordinate restrictions of the two end blocks on signed lines. -/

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

theorem hEndComplementSingleBlock
    {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] (e : I ⊕ J ≃ K) (j : J) :
    symplecticCoordinateLieEquiv e (quaternionicCompactBlockLieHom I J
        (0, (minusculeDiagonal (Pi.single j (1 : ℂ))).val)) =
      (minusculeDiagonal (Pi.single (e (.inr j)) (1 : ℂ))).val := by
  have hz : (minusculeDiagonal (0 : I → ℂ)).val = 0 := by
    change symplecticLevi (Matrix.diagonal (0 : I → ℂ)) = 0
    rw [Matrix.diagonal_zero', map_zero]
  rw [← hz, quaternionicCompactBlocks_diagonal, symplecticCoordinateLieEquiv_diagonal]
  apply congrArg (fun d ↦ (minusculeDiagonal d).val)
  funext k
  obtain ⟨k, rfl⟩ := e.surjective k
  cases k <;> simp [Pi.single_apply, e.injective.eq_iff]

theorem hSymplecticCoordinateDiagonalSingle
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) (j : I) :
    symplecticCoordinateLieEquiv e (minusculeDiagonal (Pi.single j (1 : ℂ))).val =
      (minusculeDiagonal (Pi.single (e j) (1 : ℂ))).val := by
  rw [symplecticCoordinateLieEquiv_diagonal]
  apply congrArg (fun d ↦ (minusculeDiagonal d).val)
  funext k
  obtain ⟨k, rfl⟩ := e.surjective k
  simp [Pi.single_apply, e.injective.eq_iff]

theorem hSymplecticCoordinateLine
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) (i : I) (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
    symplecticCoordinateLieEquiv e (minusculeLineLieHom i X) =
      minusculeLineLieHom (e i) X := by
  have hb (k : Fin 3) : symplecticCoordinateLieEquiv e
        (minusculeLineLieHom i (TauCeti.slFinTwoBasis ℂ k)) =
      minusculeLineLieHom (e i) (TauCeti.slFinTwoBasis ℂ k) := by
    rw [minusculeLineLieHom_basis, minusculeLineLieHom_basis]
    fin_cases k <;> apply Subtype.ext
    all_goals
      rw [symplecticCoordinateLieEquiv_val]
      ext (u | u) (v | v)
    all_goals
      obtain ⟨u, rfl⟩ := e.surjective u
      obtain ⟨v, rfl⟩ := e.surjective v
      simp [symplecticCoordinateReindex, Matrix.reindexAlgEquiv,
        Matrix.reindex_apply, minusculeLongRoot, minusculeNegativeLongRoot,
        minusculeDiagonal, symplecticUpper, symmetricRoot, symplecticLevi,
        symplecticLeviMatrix, Matrix.fromBlocks, Matrix.single_apply,
        Matrix.diagonal_apply, Pi.single_apply, e.injective.eq_iff]
  let L := (symplecticCoordinateLieEquiv e).toLinearMap.comp
    (minusculeLineLieHom i).toLinearMap
  have he : L = (minusculeLineLieHom (e i)).toLinearMap :=
    (TauCeti.slFinTwoBasis ℂ).ext hb
  exact LinearMap.congr_fun he X

theorem hSymplecticFirstBlockLine
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (i : I) (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
    quaternionicCompactBlockLieHom I J (minusculeLineLieHom i X, 0) =
      minusculeLineLieHom (.inl i : I ⊕ J) X := by
  have hb (k : Fin 3) : quaternionicCompactBlockLieHom I J
        (minusculeLineLieHom i (TauCeti.slFinTwoBasis ℂ k), 0) =
      minusculeLineLieHom (.inl i : I ⊕ J) (TauCeti.slFinTwoBasis ℂ k) := by
    rw [minusculeLineLieHom_basis, minusculeLineLieHom_basis]
    fin_cases k <;> apply Subtype.ext
    all_goals
      ext ((u | u) | (v | v)) ((w | w) | (z | z)) <;>
        simp [quaternionicCompactBlockLieHom, quaternionicCompactBlockCoordinates,
          Matrix.reindexAlgEquiv, Matrix.reindex_apply, minusculeLongRoot,
          minusculeNegativeLongRoot, minusculeDiagonal, symplecticUpper,
          symmetricRoot, symplecticLevi, symplecticLeviMatrix, Matrix.fromBlocks,
          Matrix.single_apply, Matrix.diagonal_apply, Pi.single_apply]
  let L := (quaternionicCompactBlockLieHom I J).toLinearMap.comp
    ((minusculeLineLieHom i).toLinearMap.prod
      (0 : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] LieAlgebra.Symplectic.sp J ℂ))
  have he : L = (minusculeLineLieHom (.inl i : I ⊕ J)).toLinearMap := by
    apply (TauCeti.slFinTwoBasis ℂ).ext
    exact hb
  exact LinearMap.congr_fun he X

theorem hEndLocalPairedLine (a : QuaternionicOrdinaryChamber (n + 1))
    (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
    (endTensorLocalHom m) a
        ((endPositiveStandardEquiv m) (minusculeLineLieHom (0 : Fin (m + 1)) X),
          minusculeLineLieHom (0 : Fin 1) X) =
      (minusculeLineLieHom ((a.1.symm 0).castAdd m) X,
        minusculeLineLieHom (a.1.symm 0) X) := by
  apply Prod.ext
  · change symplecticCoordinateLieEquiv
      ((quaternionicFirstEndPositiveIndices n m).trans ((positiveChamberPermutation m) a).symm)
        (quaternionicCompactBlockLieHom (Fin (1 + m)) (Fin n)
          (symplecticCoordinateLieEquiv (finCongr (Nat.add_comm m 1))
            (minusculeLineLieHom (0 : Fin (m + 1)) X), 0)) = _
    rw [hSymplecticCoordinateLine, hSymplecticFirstBlockLine, hSymplecticCoordinateLine]
    apply congrArg (fun i ↦ minusculeLineLieHom i X)
    change ((positiveChamberPermutation m) a).symm
      (quaternionicFirstEndPositiveIndices n m (.inl 0)) = (a.1.symm 0).castAdd m
    rw [quaternionicFirstEndPositiveIndices_first]
    apply ((positiveChamberPermutation m) a).injective
    rw [Equiv.apply_symm_apply, hPositiveChamberPermutationLine, Equiv.apply_symm_apply]
    exact Fin.ext rfl
  · change symplecticCoordinateLieEquiv
      ((quaternionicFirstEndNegativeIndices n).trans a.1.symm)
        (quaternionicCompactBlockLieHom (Fin 1) (Fin n)
          (minusculeLineLieHom (0 : Fin 1) X, 0)) = _
    rw [hSymplecticFirstBlockLine, hSymplecticCoordinateLine]
    apply congrArg (fun i ↦ minusculeLineLieHom i X)
    change a.1.symm (quaternionicFirstEndNegativeIndices n (.inl 0)) = a.1.symm 0
    rw [quaternionicFirstEndNegativeIndices_first]

theorem hEndFirstSingleBlock
    {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] (e : I ⊕ J ≃ K) (j : I) :
    symplecticCoordinateLieEquiv e (quaternionicCompactBlockLieHom I J
        ((minusculeDiagonal (Pi.single j (1 : ℂ))).val, 0)) =
      (minusculeDiagonal (Pi.single (e (.inl j)) (1 : ℂ))).val := by
  have hz : (minusculeDiagonal (0 : J → ℂ)).val = 0 := by
    change symplecticLevi (Matrix.diagonal (0 : J → ℂ)) = 0
    rw [Matrix.diagonal_zero', map_zero]
  rw [← hz, quaternionicCompactBlocks_diagonal, symplecticCoordinateLieEquiv_diagonal]
  apply congrArg (fun d ↦ (minusculeDiagonal d).val)
  funext k
  obtain ⟨k, rfl⟩ := e.surjective k
  cases k <;> simp [Pi.single_apply, e.injective.eq_iff]

end ClassicalFPP.SectionFive.Chamber
