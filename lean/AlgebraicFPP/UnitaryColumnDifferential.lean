import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryColumnBlocks
import AlgebraicFPP.UnitaryCompactTangent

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
local notation "P₀" => compactUnitaryMatrixPair p q
local notation "V" => (Fin (p+q) → ℂ)
local notation "C₀" => compactUnitaryFactorCoordinates p q

attribute [local instance 100] LieRing.ofAssociativeRing
open UnitarySection
open scoped ContDiff Manifold Matrix.Norms.Operator

theorem unitary_columns_curve (x : UnitaryCompactMatrixGroup p q) :
    (U).map (unitaryCompactMatrixPoint (C₀) x) =
      unitaryBlockDiagonal x.1.val x.2.val := by
  rw [unitary_columns_at p q _ (map_zero _)]
  exact congrArg₂ unitaryBlockDiagonal
    (Matrix.ext (unitaryCompactMatrixPoint_top _ x))
    (Matrix.ext (unitaryCompactMatrixPoint_bottom _ x))

/-- The differential of the defining action has image all pairs of
diagonal blocks. No central trace condition is imposed at this stage. -/
theorem unitary_columns_onto (X : Matrix (Fin p) (Fin p) ℂ)
    (Y : Matrix (Fin q) (Fin q) ℂ) :
    ∃ D, (P₀).inclusion D = unitaryBlockDiagonal X Y := by
  let ε : ℝ → (B) →ₐ[ℂ] ℂ := fun t ↦
    unitaryCompactMatrixPoint (C₀) (expCurve X t, expCurve Y t)
  have hd : ∀ z, DifferentiableAt ℝ (fun t ↦ ε t z) 0 :=
    unitaryCompactMatrixPoint_curve_differentiable (C₀) _ _
      (expCurve_smooth X) (expCurve_smooth Y)
  have h0 : ε 0 = (1 : WithConv ((B) →ₐ[ℂ] ℂ)).ofConv := by
    dsimp only [ε]
    rw [expCurve_zero,expCurve_zero,unitaryCompactMatrixPoint_one]
  refine ⟨coordinateCurveTangent ε hd h0,?_⟩
  rw [unitary_columns_tangent]
  ext i j
  apply (coordinateCurveTangent_hasDerivAt ε hd h0 ((U) i j)).unique
  change HasDerivAt (fun t : ℝ ↦ ((U).map (ε t)) i j) _ _
  have he : (fun t : ℝ ↦ ((U).map (ε t)) i j) =
      (fun t ↦ unitaryBlockDiagonal (expCurve X t).val (expCurve Y t).val i j) :=
    funext fun t ↦ congrArg (fun Z : UnitaryMatrixLie p q ↦ Z i j)
      (unitary_columns_curve p q (expCurve X t,expCurve Y t))
  rw [he]
  simp only [unitaryBlockDiagonal,submatrix_apply]
  cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j <;>
    simp only [fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,
      fromBlocks_apply₂₂,Matrix.zero_apply] <;>
    first | exact expCurve_entry_derivative _ _ _ | exact hasDerivAt_const _ _

end ClassicalFPP.CompactFactor
