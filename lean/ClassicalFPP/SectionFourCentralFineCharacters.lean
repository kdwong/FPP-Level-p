import ClassicalFPP.SectionFourCentralRationalCharacters
import ClassicalFPP.SectionFourZeroSignCoordinates
import ClassicalFPP.SectionFourScalarCompactLevi
import ClassicalFPP.FiniteOrderPairCharacters

/-! The prescribed fine character of the actual finite diagonal sign Cartan. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct Classical

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

theorem zeroSignRestriction_native_matrix (r : ℕ) :
    ((compactUniversalCayleyMatrix r).toBlocks₂₂).map (zeroSignRestriction r) =
      Matrix.diagonal (zeroSignCoordinate r) := by
  change ((scalarSymplecticCayley (compactComplexDefiningMatrix r)).map
    (zeroSignRestriction r).toAlgHom).toBlocks₂₂ = _
  rw [scalarSymplecticCayley_map]
  have h := zeroSignRestrictionAlgHom_matrix r
  change (compactComplexDefiningMatrix r).map (zeroSignRestriction r).toAlgHom = zeroSignMatrix r at h
  rw [h, zeroSignMatrix, scalarSymplecticCayley_doubled]
  rfl

/-- The product of the first k distinct coordinate characters of the
finite diagonal sign Cartan. -/
def centralZeroSignCharacter {r k : ℕ} (hk : k ≤ r) :
    GroupLike ℂ (ZeroSignCoordinateAlgebra r) :=
  ⟨MonoidAlgebra.of ℂ (ZeroSignCharacters r)
    (∏ i ∈ (centralExteriorSubset hk).val, Multiplicative.ofAdd (Pi.single i 1)),
    MonoidAlgebra.isGroupLikeElem_of _⟩

theorem centralZeroSignCharacter_value {r k : ℕ} (hk : k ≤ r) :
    (centralZeroSignCharacter hk : ZeroSignCoordinateAlgebra r) =
      ∏ i ∈ (centralExteriorSubset hk).val, zeroSignCoordinate r i := by
  change MonoidAlgebra.of ℂ (ZeroSignCharacters r) _ = _
  simp only [map_prod, zeroSignCoordinate]

theorem centralZeroSignCharacter_square {r k : ℕ} (hk : k ≤ r) :
    (centralZeroSignCharacter hk : ZeroSignCoordinateAlgebra r) ^ 2 = 1 := by
  change (MonoidAlgebra.of ℂ (ZeroSignCharacters r) _) ^ 2 = 1
  rw [pow_two, ← map_mul, zeroSignCharacter_mul_self, map_one]

abbrev centralFineCharacter {r k : ℕ} {t : Type} [LieRing t] [LieAlgebra ℂ t]
    (T : GKCoordinates (ZeroSignCoordinateAlgebra r) t) [T.Presentation] (hk : k ≤ r) : Representations.{0} T :=
  squareOneGKModule T (centralZeroSignCharacter hk) (centralZeroSignCharacter_square hk)

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

/-- The fine-character occurrence is proved for the prescribed original
compact type and the actual finite Cartan restriction. -/
theorem original_compact_central_fine_character {n k : ℕ} (hk : k ≤ n + 1)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
    (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1)
        (fun i ↦ ((if i.val < k then 1 else 0 : ℤ) : ℂ)))) :
    ∃ v : Fin δ.dim → ℂ, v ≠ 0 ∧
      TensorProduct.map LinearMap.id (zeroSignRestriction (n + 1)).toLinearMap (δ.action.coact v) =
        v ⊗ₜ[ℂ] (centralZeroSignCharacter hk : ZeroSignCoordinateAlgebra (n + 1)) := by
  rw [centralZeroSignCharacter_value]
  exact original_compact_exterior_restrict_character hk δ hδ
    (zeroSignRestriction (n + 1)) (zeroSignCoordinate (n + 1))
    (zeroSignRestriction_native_matrix (n + 1))

end ClassicalFPP.SectionFour
