import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryCompactRealization
import ClassicalFPP.SectionSixCompactUnitaryPair
import AlgebraicFPP.OrthogonalProductGraph
import ClassicalFPP.PointRepresentation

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

theorem defining_columns_injective :
    Function.Injective (tangentMatrix (d₀) (b₀)) := by
  intro D E h
  apply compactUnitaryMatrixPair_tangent_injective n 0
  rw [tangentMatrix, tangentMatrix, LinearMap.toMatrix_eq_toMatrix'] at h
  exact h

theorem defining_columns_tangent (D : AlgebraicGroupLieAlgebra ℂ (A)) :
    tangentMatrix (d₀) (b₀) D = (W₀).map (tangentFunctional (A) D) := by
  rw [tangentMatrix, LinearMap.toMatrix_eq_toMatrix']
  have he := (rationalDefiningDifferentialMatrix_eq (d₀) D).symm
  exact he.trans (congrArg
    (fun Z : Matrix (Fin (n+0)) (Fin (n+0)) (A) ↦ Z.map (tangentFunctional (A) D))
    (compactUnitaryDefiningRepresentation_coefficients n 0))

/-- The compact matrix coordinates generate the restricted group as
an algebraic subgroup of the general linear group. -/
theorem defining_columns_faithful (p : WithConv ((A) →ₐ[ℂ] ℂ))
    (h : pointRepresentation (d₀) p = 1) : p = 1 := by
  let r := compactUnitaryFactorRestriction n 0
  have hs : Function.Surjective r := compactLeviGeneralLinearRestriction_surjective _ _
  let e := (1 : WithConv ((A) →ₐ[ℂ] ℂ))
  have ha : atPoint p.ofConv (d₀) = atPoint e.ofConv (d₀) :=
    h.trans (map_one (pointRepresentation (d₀))).symm
  have hm := congrArg (LinearMap.toMatrixAlgEquiv' : Module.End ℂ (V₀) ≃ₐ[ℂ]
    Matrix (Fin n) (Fin n) ℂ) ha
  have hm' := (compactUnitaryDefiningRepresentation_point n 0 p.ofConv).symm.trans
    (hm.trans (compactUnitaryDefiningRepresentation_point n 0 e.ofConv))
  rw [← compactUnitaryFactorRestriction_matrix n 0] at hm'
  have hj : p.ofConv.comp r.toAlgHom = e.ofConv.comp r.toAlgHom := by
    apply coordinateHopfAlgebra_algHom_ext ℂ (n+0)
    intro i j
    exact congrArg (fun Z ↦ Z i j) hm'
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro a
  obtain ⟨y, rfl⟩ := hs a
  exact AlgHom.congr_fun hj y

end ClassicalFPP.CompactFactor
