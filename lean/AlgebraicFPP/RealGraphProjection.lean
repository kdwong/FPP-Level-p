import AlgebraicFPP.GraphTangentCriterion

/-! Compact covering projection from an identified tangent graph. -/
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

variable {R : Type} [CommRing R] [HopfAlgebra ℝ R]
    (r : W →ₐc[ℝ] R) (s₀ : (ℂ ⊗[ℝ] W) →ₐc[ℂ] (ℂ ⊗[ℝ] R))
    (hcomp : Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) (r.comp i) =
      s₀.comp (Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) i))

include hcomp in
/-- Suppose that the real directions generate no extra complex tangent
vectors. If the projection maps the prescribed subspace bijectively
onto the tangent algebra downstairs, it defines a compact cover. -/
theorem projection_of_tangent_graph [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))]
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A)) (hc : ∀ x : C, x*x = x → x = 0 ∨ x = 1)
    (hs : Function.Surjective s₀)
    (hl : ∀ D ∈ U, ∃ E, coordinateTangentMap s₀ E = D)
    (ht : ∀ E, coordinateTangentMap s₀ E ∈ U)
    (hu : ∀ t, ∃! D, D ∈ U ∧ coordinateTangentMap (π₀) D = t) :
    ∃ p : Inflation A R, p.pullℂ = s₀.comp (π₀) ∧
      ∀ E, p.tangent E = coordinateTangentMap (π₀) (coordinateTangentMap s₀ E) := by
  have h := tangent_graph_bijective (π₀) s₀ U hs ht hl hu
  obtain ⟨p,hp,hE⟩ :=
    inflation_of_graph_map hA hc (s₀.comp (π₀)) (r.comp i) hcomp h
  refine ⟨p,hp,fun E ↦ ?_⟩
  rw [hE,coordinateTangentMap_comp,LieHom.comp_apply]

end ClassicalFPP.CompactFactor
