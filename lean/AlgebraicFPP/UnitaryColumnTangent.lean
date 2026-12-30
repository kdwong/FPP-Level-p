import SharedGK.Modules.Basic
import AlgebraicFPP.FaithfulUnitaryColumns
import AlgebraicFPP.UnitaryTangentCurves
import ClassicalFPP.SectionFourUnitaryCompactEvaluation
import ClassicalFPP.SectionFourCoordinateCurveDifferential

noncomputable section
open scoped Classical TensorProduct ComplexConjugate
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open Langlands.LinearAlgebraicGroups TauCeti.Comodule Module WithConv
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 470000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CompactFactor
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open ABPTV SectionFour SectionSix TauCeti.GeneralLinear

variable (n : ℕ)
local notation "U₀" => CompactUnitaryFactorAlgebra n 0
local notation "A" => ℂ ⊗[ℝ] (U₀)
local notation "V₀" => Fin n → ℂ
local notation "d₀" => compactUnitaryDefiningRepresentation n 0
local notation "b₀" => Pi.basisFun ℂ (Fin n)
local notation "W₀" => (compactUnitaryFactorUniversal n 0).val

open UnitarySection
open scoped ContDiff Manifold Matrix.Norms.Operator

private theorem block_top_entry (i j : Fin n) :
    (W₀) i j = (compactUnitaryFactorCoordinates n 0).topEntry i j := by
  have hl (k : Fin n) :
      (finSumFinEquiv : Fin n ⊕ Fin 0 ≃ Fin (n + 0)).symm k = Sum.inl k := by
    apply finSumFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [compactUnitaryFactorUniversal_coordinate_entries]
  change (Matrix.fromBlocks (compactUnitaryFactorCoordinates n 0).topEntry 0 0
    (compactUnitaryFactorCoordinates n 0).bottomEntry)
     ((finSumFinEquiv : Fin n ⊕ Fin 0 ≃ Fin (n+0)).symm i)
     ((finSumFinEquiv : Fin n ⊕ Fin 0 ≃ Fin (n+0)).symm j) = _
  rw [hl, hl, Matrix.fromBlocks_apply₁₁]

/-- Every complex matrix occurs as the derivative of the defining
representation. The second factor of the compact pair has rank zero. -/
theorem defining_columns_surjective : Function.Surjective (tangentMatrix (d₀) (b₀)) := by
  intro X
  let C := compactUnitaryFactorCoordinates n 0
  let Y : Matrix (Fin 0) (Fin 0) ℂ := 0
  let ε : ℝ → (A) →ₐ[ℂ] ℂ := fun t ↦
    unitaryCompactMatrixPoint C (expCurve X t, expCurve Y t)
  have hd : ∀ z, DifferentiableAt ℝ (fun t ↦ ε t z) 0 :=
    unitaryCompactMatrixPoint_curve_differentiable C _ _ (expCurve_smooth X) (expCurve_smooth Y)
  have h0 : ε 0 = (1 : WithConv ((A) →ₐ[ℂ] ℂ)).ofConv := by
    dsimp only [ε]
    rw [expCurve_zero, expCurve_zero, unitaryCompactMatrixPoint_one]
  refine ⟨coordinateCurveTangent ε hd h0,?_⟩
  rw [defining_columns_tangent]
  ext i j
  rw [Matrix.map_apply, block_top_entry]
  have he : HasDerivAt (fun t : ℝ ↦ (expCurve X t).val i j)
      (tangentFunctional (A) (coordinateCurveTangent ε hd h0) (C.topEntry i j)) 0 := by
    simpa only [ε, unitaryCompactMatrixPoint_top] using
      coordinateCurveTangent_hasDerivAt ε hd h0 (C.topEntry i j)
  exact he.unique (expCurve_entry_derivative X i j)

end ClassicalFPP.CompactFactor
