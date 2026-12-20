import ClassicalFPP.SectionFourOriginalNativeCompactAction
import ClassicalFPP.SectionFourUnitaryDatumTranslation
import ClassicalFPP.SectionFourCharacterTwistTypes

noncomputable section
open Matrix WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

def characterTwistCompactType {A₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
    (c : GroupLike ℂ (ℂ ⊗[ℝ] A₀)) (τ : CompactType A₀) : CompactType A₀ where
  dim := τ.dim
  action := letI := τ.action; RationalComodule.twist c
  simple := characterTwist_simple c τ.action τ.simple

private theorem compact_twist_atPoint {A₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
    (c : GroupLike ℂ (ℂ ⊗[ℝ] A₀)) (τ : CompactType A₀)
    (k : (ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ) (v : Fin τ.dim → ℂ) :
    atPoint k (characterTwistCompactType c τ).action v = k (c : ℂ ⊗[ℝ] A₀) • atPoint k τ.action v := by
  change LinearMap.tensorComponent k.toLinearMap
    (shift (Fin τ.dim → ℂ) (c : ℂ ⊗[ℝ] A₀) (τ.action.coact v)) =
      k (c : ℂ ⊗[ℝ] A₀) • LinearMap.tensorComponent k.toLinearMap (τ.action.coact v)
  generalize τ.action.coact v = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw, smul_add]
  | tmul v b => simp [shift, LinearMap.lTensor_tmul, smul_smul]

private theorem upper_unipotent_det {m : ℕ} (U : Matrix.GeneralLinearGroup (Fin m) ℂ)
    (hU : UnitaryCompactCoordinates.IsUpperUnipotent U) : U.val.det = 1 := by
  have ht : U.val.IsUpperTriangular := hU.2
  rw [Matrix.det_of_isUpperTriangular ht]
  simp only [hU.1, Finset.prod_const_one]

private theorem translated_diagonal_character {p q : ℕ}
    (t : Fin p → ℂˣ) (s : Fin q → ℂˣ) (a : Fin p → ℤ) (b : Fin q → ℤ) (n : ℕ) :
    ((∏ i, (t i : ℂ)) * ∏ j, (s j : ℂ)) ^ n *
      ((∏ i, (t i : ℂ) ^ a i) * ∏ j, (s j : ℂ) ^ b j) =
        (∏ i, (t i : ℂ) ^ (a i + (n : ℤ))) * ∏ j, (s j : ℂ) ^ (b j + (n : ℤ)) := by
  have ht (i : Fin p) : (t i : ℂ) ^ (a i + (n : ℤ)) =
      (t i : ℂ) ^ a i * (t i : ℂ) ^ n := by
    rw [zpow_add₀ (Units.ne_zero (t i)), zpow_natCast]
  have hs (j : Fin q) : (s j : ℂ) ^ (b j + (n : ℤ)) =
      (s j : ℂ) ^ b j * (s j : ℂ) ^ n := by
    rw [zpow_add₀ (Units.ne_zero (s j)), zpow_natCast]
  simp_rw [ht, hs]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow, mul_pow]
  ring

private theorem determinant_twist_highestWeight {A₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
    {p q : ℕ} (C : UnitaryCompactCoordinates A₀ p q)
    (c : GroupLike ℂ (ℂ ⊗[ℝ] A₀)) (n : ℕ)
    (hc : ∀ k : WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ),
      k.ofConv (c : ℂ ⊗[ℝ] A₀) = (((C.points k).1).val.det * ((C.points k).2).val.det) ^ n)
    (τ : CompactType A₀) (μ : UnitaryWeight p q) (hμ : C.HasHighestWeight τ μ) :
    C.HasHighestWeight (characterTwistCompactType c τ) (translateUnitaryWeight μ (n : ℤ)) := by
  obtain ⟨a, b, ha, hb, v, hv, hd, hu⟩ := hμ
  refine ⟨fun i ↦ a i + (n : ℤ), fun j ↦ b j + (n : ℤ), ?_, ?_, v, hv, ?_, ?_⟩
  · intro i
    change μ.top i + ((n : ℤ) : ℝ) = ((a i + (n : ℤ) : ℤ) : ℝ)
    rw [ha, Int.cast_add]
  · intro j
    change μ.bottom j + ((n : ℤ) : ℝ) = ((b j + (n : ℤ) : ℤ) : ℝ)
    rw [hb, Int.cast_add]
  · intro k t s ht hs
    rw [compact_twist_atPoint, hd k t s ht hs, hc, ht, hs,
      Matrix.det_diagonal, Matrix.det_diagonal, smul_smul, translated_diagonal_character]
    rfl
  · intro k ht hs
    rw [compact_twist_atPoint, hu k ht hs, hc,
      upper_unipotent_det _ ht, upper_unipotent_det _ hs, one_mul, one_pow, one_smul]

variable (p q : ℕ) (a : ℝ) (ha : 0 < a)
local notation "B" => ℂ ⊗[ℝ] compactFactorCoordinateAlgebra p q a
local notation "F" => originalNativePositiveDefiningModule p q a ha
local notation "f" => originalNativePositiveDefiningBasis p q a ha
local notation "C" => originalNativeUnitaryCompactCoordinates p q a ha

theorem originalNativeDeterminant_compact_value (n : ℕ) (k : WithConv (B →ₐ[ℂ] ℂ)) :
    k.ofConv ((originalNativePositiveDeterminantCharacter p q a ha n).value : B) =
      ((((C).points k).1).val.det * (((C).points k).2).val.det) ^ (n + 1) := by
  have hc : k.ofConv (pairDeterminantCoefficient F) = (atPoint k.ofConv (F).coaction).det := by
    letI := (F).coaction
    exact (det_atPoint k.ofConv (F).coaction).symm
  change k.ofConv (pairDeterminantCoefficient F ^ (n + 1)) = _
  rw [map_pow, hc, ← LinearMap.det_toMatrix (f), originalNativeDefining_compact_coordinates,
    originalNativeCompactUnit_points, unitaryBlockDiagonal, Matrix.det_submatrix_equiv_self,
    Matrix.det_fromBlocks_zero₂₁]

/-- The actual native determinant twist has exactly the prescribed
common translation on both compact highest-weight rows. -/
theorem originalNativeDeterminant_highestWeight (n : ℕ)
    (τ : CompactType (compactFactorCoordinateAlgebra p q a)) (μ : UnitaryWeight p q)
    (hμ : (C).HasHighestWeight τ μ) :
    (C).HasHighestWeight
      (characterTwistCompactType (originalNativePositiveDeterminantCharacter p q a ha n).value τ)
      (translateUnitaryWeight μ ((n + 1 : ℕ) : ℤ)) :=
  determinant_twist_highestWeight (C) (originalNativePositiveDeterminantCharacter p q a ha n).value
    (n + 1) (originalNativeDeterminant_compact_value p q a ha n) τ μ hμ

end ClassicalFPP.SectionFour
