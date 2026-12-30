import AlgebraicFPP.GeneratedRealSubgroup
import ClassicalFPP.RealCoordinateLift
import ClassicalFPP.ComplexCoordinateConjugation
import ClassicalFPP.CoordinateTangentConjugation

/-! Recovery of all complex directions from the real curves. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "B" => ℂ ⊗[ℝ] A
local notation "G" => WithConv (A →ₐ[ℝ] ℝ)

open scoped ComplexConjugate
local notation "δ" => CoordinateConjugation.complexification A
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)

/-- Evaluation on a real coordinate, as a linear form on the tangent Lie algebra. -/
def realEvaluation (a : A) : Module.Dual ℂ (𝔨) where
  toFun D := tangentFunctional (B) D (1 ⊗ₜ[ℝ] a)
  map_add' D E := by
    change Coalgebra.counit (R := ℂ) (D.val (1 ⊗ₜ[ℝ] a) + E.val (1 ⊗ₜ[ℝ] a)) = _
    exact map_add _ _ _
  map_smul' c D := by
    change Coalgebra.counit (R := ℂ) (c • D.val (1 ⊗ₜ[ℝ] a)) = _
    exact map_smul _ _ _

theorem realEvaluation_conj (a : A) (D : 𝔨) :
    realEvaluation a ((δ).tangent D) = conj (realEvaluation a D) := by
  change tangentFunctional (B) ((δ).tangent D) (1 ⊗ₜ[ℝ] a) = _
  rw [← (δ).functional_tangent]
  change conj (tangentFunctional (B) D ((δ).equiv (1 ⊗ₜ[ℝ] a))) = _
  rw [CoordinateConjugation.complexification_tmul,map_one]
  rfl

variable (U : Submodule ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)))

theorem subspace_lift (T : Submodule ℂ (𝔨))
    (hT : ∀ X ∈ U, (∀ a : A, ∃ b : ℝ, realEvaluation a X = (b:ℂ)) → X ∈ T)
    (D : 𝔨) (h : D ∈ U) (h' : (δ).tangent D ∈ U) : D ∈ T := by
  have hh (X) (hX : X ∈ U) (he : ∀ a : A, ∃ b : ℝ, realEvaluation a X = (b:ℂ)) :
      ∃ y, T.subtype y = X := ⟨⟨X,hT X hX he⟩,rfl⟩
  obtain ⟨Y,hY⟩ := lift_of_real_evaluations U T.subtype (realEvaluation (A := A)) hh
    D ((δ).tangent D) h h' (fun a ↦ realEvaluation_conj a D)
  exact hY ▸ (show T.subtype Y ∈ T from Y.property)

variable (S : Set (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)))

theorem real_direction (X : 𝔨) (hX : X ∈ S)
    (he : ∀ a : A, ∃ b : ℝ, realEvaluation a X = (b:ℂ)) :
    X ∈ (coordinateTangentMap (restrict S)).toLinearMap.range := by
  obtain ⟨Z,hZ⟩ := ClassicalLinearRealGroup.real_tangent X he
  exact tangent_lift (U := S) (D := X) (Z := Z) hX hZ

/-- The complex tangent algebra of the generated subgroup contains
the whole conjugation-stable subspace of prescribed directions. -/
theorem generated_lift (hU : ∀ X ∈ U, X ∈ S)
    (D : 𝔨) (h : D ∈ U) (h' : (δ).tangent D ∈ U) :
    ∃ E, coordinateTangentMap (restrict S) E = D :=
  subspace_lift U (coordinateTangentMap (restrict S)).toLinearMap.range
    (fun X hX ↦ real_direction S X (hU X hX)) D h h'

end ClassicalFPP.CompactFactor
