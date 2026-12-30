import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryDeterminantEquation
import AlgebraicFPP.DeterminantRow

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

open Matrix TauCeti.GeneralLinear
open ABPTV SectionFour SectionSix
variable (p q : ℕ)
local notation "L" => CompactUnitaryFactorAlgebra p q
local notation "B" => ℂ ⊗[ℝ] (L)
local notation "I" => Fin (p+q)
local notation "U" => (compactUnitaryFactorUniversal p q).val

/-- Row normalization preserves the compact real points of both blocks.
This applies even when one block has size zero. -/
theorem specialCompact_real_retraction (i : I) (z : B) (hz : z * (U).det = 1)
    (a : (L) →ₐ[ℝ] ℝ) : ∃ s : WithConv ((L) →ₐ[ℝ] ℝ),
      (rowScalar i z * (U)).map (complexPoint (L) a) = (U).map (complexPoint (L) s.ofConv) := by
  let f := complexPoint (L) a
  have he (b) : (U).map (complexPoint (L) b) = compactUnitaryPointMatrix p q b :=
    (compactUnitaryDefiningRepresentation_point p q _).symm
  have hz' : f z * (compactUnitaryPointMatrix p q a).det = 1 := by
    rw [← he]
    change f z * ((U).map f).det = 1
    rw [← AlgHom.mapMatrix_apply,← AlgHom.map_det,← map_mul,hz,map_one]
  have hu := rowScalar_preserves i _ _ hz' (compactUnitaryPointMatrix_unitary p q a)
  have hc : Commute (rowScalar i (f z) * compactUnitaryPointMatrix p q a)
      (complexRotationDiagonal (compactFactorSignedLevel p q 1)) :=
    (rowScalar_diagonal i (f z) (fun j ↦ (compactFactorSignedLevel p q 1 j : ℂ))).mul_left
      (compactUnitaryPointMatrix_commutes p q a)
  obtain ⟨b,hb⟩ := (compactUnitaryPointMatrix_image p q _).mpr ⟨hu,hc⟩
  refine ⟨toConv b,?_⟩
  rw [← AlgHom.mapMatrix_apply,map_mul,AlgHom.mapMatrix_apply,AlgHom.mapMatrix_apply,
    rowScalar_map,he,he]
  exact hb.symm

end ClassicalFPP.CompactFactor
