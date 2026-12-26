import ClassicalFPP.SectionFiveQuaternionicLineRestriction
import ClassicalFPP.SectionFiveQuaternionicRationalLinePrimitive
import ClassicalFPP.ProductCoordinateTangent

/-! The differential of the prescribed rational line restriction is the existing long-root inclusion. -/

noncomputable section
open Matrix LieAlgebra ClassicalFPP.RationalComodule Langlands.ClassicalAndExceptionalGroups
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable (r : ℕ) (i : Fin r)
local notation "B₁" => ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra 1

private def lineMatrix : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ →ₗ[ℂ]
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ where
  toFun M := M (.inl 0) (.inl 0) • Matrix.single (.inl i) (.inl i) 1 +
    M (.inl 0) (.inr 0) • Matrix.single (.inl i) (.inr i) 1 +
    M (.inr 0) (.inl 0) • Matrix.single (.inr i) (.inl i) 1 +
    M (.inr 0) (.inr 0) • Matrix.single (.inr i) (.inr i) 1
  map_add' M N := by
    simp only [Matrix.add_apply, add_smul]
    abel
  map_smul' c M := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply]

private theorem lineInclusion_map_vanishing_one {R : Type*} [CommRing R]
    (f : R → ℂ) (h0 : f 0 = 0) (h1 : f 1 = 0)
    (g : Matrix.symplecticGroup (Fin 1) R) :
    (symplecticLineInclusion (Fin r) R i g).val.map f = lineMatrix r i (g.val.map f) := by
  ext (j | j) (k | k) <;> by_cases hji : j = i <;> by_cases hki : k = i <;>
    by_cases hjk : j = k <;>
    simp [lineMatrix, symplecticLineInclusion, symplecticLineProduct,
      symplecticLineProductMatrix, Matrix.coe_reindexRingEquiv, Matrix.reindex_apply,
      symplecticLineIndices, Matrix.blockDiagonal_apply, Pi.mulSingle_apply,
      Matrix.single_apply, Matrix.one_apply, hji, hki, hjk, h0, h1, eq_comm]
  all_goals simp_all [Matrix.one_apply, eq_comm]

private theorem minusculeLineLieHom_matrix
    (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
    (minusculeLineLieHom i X).val = lineMatrix r i (minusculeLineLieHom (0 : Fin 1) X).val := by
  let F := ((LieAlgebra.Symplectic.sp (Fin r) ℂ).incl.toLinearMap).comp
    (minusculeLineLieHom i).toLinearMap
  let G := (lineMatrix r i).comp
    (((LieAlgebra.Symplectic.sp (Fin 1) ℂ).incl.toLinearMap).comp
      (minusculeLineLieHom (0 : Fin 1)).toLinearMap)
  have he : F = G := by
    apply (TauCeti.slFinTwoBasis ℂ).ext
    intro k
    change (minusculeLineLieHom i (TauCeti.slFinTwoBasis ℂ k)).val =
      lineMatrix r i (minusculeLineLieHom (0 : Fin 1) (TauCeti.slFinTwoBasis ℂ k)).val
    rw [minusculeLineLieHom_basis, minusculeLineLieHom_basis]
    fin_cases k <;>
      ext (j | j) (k | k) <;> by_cases hji : j = i <;> by_cases hki : k = i <;>
        simp [lineMatrix, minusculeLongRoot, minusculeNegativeLongRoot,
          minusculeDiagonal, SectionFour.symplecticUpper, SectionFour.symmetricRoot,
          SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix,
          Matrix.single_apply, Matrix.diagonal_apply, Pi.single_apply, hji, hki, eq_comm]
    all_goals try (split_ifs <;> simp_all [eq_comm])
    all_goals
      intro hij
      exact (hji hij.symm).elim
  exact LinearMap.congr_fun he X

/-- The actual rational line restriction has exactly the previously
defined long-root differential, including its fixed E and F normalizations. -/
theorem quaternionicCompactLineRestriction_tangent
    (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
    quaternionicCompactDefiningLieEquiv r
      (coordinateTangentMap (quaternionicCompactLineRestriction r i)
        (quaternionicCompactLineTangentHom X)) = minusculeLineLieHom i X := by
  let D := quaternionicCompactLineTangentHom X
  let f : B₁ →ₗ[ℂ] ℂ := tangentFunctional B₁ D
  have hf0 : f 0 = 0 := map_zero f
  have hf1 : f 1 = 0 := by
    change Coalgebra.counit (R := ℂ) (D.val (1 : B₁)) = 0
    rw [D.val.map_one_eq_zero, map_zero]
  have hsmall : (toSymplecticBlocks 1 B₁ (quaternionicCompactUniversal 1).val).map f =
      (minusculeLineLieHom (0 : Fin 1) X).val := by
    have h := quaternionicCompactDefiningMatrixLieHom_apply 1 D
    change (quaternionicCompactDefiningLieEquiv 1 D).val =
      toSymplecticBlocks 1 ℂ ((quaternionicCompactUniversal 1).val.map f) at h
    change toSymplecticBlocks 1 ℂ ((quaternionicCompactUniversal 1).val.map f) = _
    rw [← h]
    change ((quaternionicCompactDefiningLieEquiv 1)
      ((quaternionicCompactDefiningLieEquiv 1).symm (minusculeLineLieHom (0 : Fin 1) X))).val = _
    rw [LieEquiv.apply_symm_apply]
  apply Subtype.ext
  change quaternionicCompactDefiningMatrixLieHom r
    (coordinateTangentMap (quaternionicCompactLineRestriction r i) D) = _
  rw [quaternionicCompactDefiningMatrixLieHom_apply, coordinateTangentMap_functional]
  change (toSymplecticBlocks r B₁ ((quaternionicCompactUniversal r).val.map
    (quaternionicCompactLineRestriction r i).toAlgHom)).map f = _
  rw [quaternionicCompactLineRestriction_toAlgHom, quaternionicCompactLineCoordinate_matrix]
  rw [lineInclusion_map_vanishing_one r i f hf0 hf1]
  change lineMatrix r i ((toSymplecticBlocks 1 B₁ (quaternionicCompactUniversal 1).val).map f) = _
  rw [hsmall, ← minusculeLineLieHom_matrix]

end ClassicalFPP.SectionFive
