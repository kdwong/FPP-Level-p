import AlgebraicFPP.RealGraphProjection
import AlgebraicFPP.GraphTangentCriterion
import AlgebraicFPP.GeneratedDominance
import AlgebraicFPP.RealCoverDifferential

/-! Projection of a generated compact subgroup with prescribed tangent graph. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

open ABPTV ABPTV.InvariantDifferentials

variable {A W : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing W] [HopfAlgebra ℝ W]
local notation "C" => ℂ ⊗[ℝ] A
local notation "B" => ℂ ⊗[ℝ] W
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (B)

variable (i : A →ₐc[ℝ] W)
local notation "π₀" => Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) i
variable (U : Submodule ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] W)))
local notation "S" => (U : Set (𝔨))
local notation "s₀" => restrict (A := W) (S)
local notation "Z" => coordinate (A := W) (S)

private theorem graph_comp {R : Type} [CommRing R] [HopfAlgebra ℝ R] (r : W →ₐc[ℝ] R) :
    Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) (r.comp i) =
      (Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) r).comp (π₀) := by
  apply DFunLike.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | tmul x y => rfl
  | add x y hx hy => rw [map_add,map_add,hx,hy]

/-- Suppose that the real directions generate no extra complex tangent
vectors. If the projection maps the prescribed subspace bijectively
onto the tangent algebra downstairs, it defines a compact cover. -/
theorem graph_cover [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))]
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A)) (hc : ∀ x : C, x*x = x → x = 0 ∨ x = 1)
    (hr : ∀ X ∈ U, (CoordinateConjugation.complexification W).tangent X ∈ U)
    (ht : ∀ E, coordinateTangentMap (s₀) E ∈ U)
    (hu : ∀ t, ∃! D, D ∈ U ∧ coordinateTangentMap (π₀) D = t) :
    ∃ p : Inflation A (Z), p.pullℂ = (s₀).comp (π₀) ∧
      ∀ E, p.tangent E = coordinateTangentMap (π₀) (coordinateTangentMap (s₀) E) :=
  projection_of_tangent_graph i U (realRestriction (generated (A := W) (S)))
    (s₀) (graph_comp i (realRestriction (generated (A := W) (S)))) hA hc (restrict_surjective (A := W) (S))
    (fun D hD ↦ generated_lift (A := W) U (S) (fun _ h ↦ h) D hD (hr D hD)) ht hu

end ClassicalFPP.CompactFactor
