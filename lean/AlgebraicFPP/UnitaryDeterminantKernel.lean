import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryDeterminantRow
import AlgebraicFPP.UnitaryCharacterSection
import AlgebraicFPP.UnitaryCompactProduct
import AlgebraicFPP.UnitaryCompactConnected
import AlgebraicFPP.CharacterKernelTangent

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

local notation "S" => specialCompact p q
local notation "D" => (ℂ ⊗[ℝ] realCoordinate (S))

/-- The algebraic closure of the determinant-one real points of the compact
product has precisely the determinant-one equation and is connected. -/
theorem specialCompact_equation [NeZero (p + q)] :
    (∀ x, restriction (S) x = 0 → ∃ a, x = ((U).det - 1) * a) ∧
    (∀ e : D, e * e = e → e = 0 ∨ e = 1) := by
  let K := UnitaryMatrixCoordinates.compactProduct p q
  let i : I := ⟨0,Nat.pos_of_ne_zero (NeZero.ne _)⟩
  let u := Matrix.GeneralLinearGroup.det (compactUnitaryFactorUniversal p q)
  let z := (↑u⁻¹ : B)
  have h : z * (U).det = 1 := u.inv_val
  exact (determinant_row_retraction K (S) (compactUnitaryFactorRestriction p q).toAlgHom
    (compactLeviGeneralLinearRestriction_surjective _ _) (U)
    (compactUnitaryFactorRestriction_matrix p q) i z h (specialCompact_iff p q)
    (fun k ↦ specialCompact_real_retraction p q i z h (K.point k).ofConv)
    (unitary_connected (compactUnitaryFactorCoordinates p q) K.algebraicPoints)).2

/-- On complex points the same equation cuts out the entire kernel. -/
theorem specialCompact_points [NeZero (p + q)] (v : (B) →ₐ[ℂ] ℂ) :
    (∃ w : (D) →ₐ[ℂ] ℂ, w.comp (restriction (S)).toAlgHom = v) ↔
      ((U).map v).det = 1 := by
  rw [← AlgHom.mapMatrix_apply,← AlgHom.map_det]
  exact character_point_iff (restriction (S)) (surjective (S)) (U).det
    (specialCompact_det p q) (specialCompact_equation p q).1 v

end ClassicalFPP.CompactFactor
