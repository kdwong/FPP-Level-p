import SharedGK.Modules.Basic
import AlgebraicFPP.GeneratedSpecialTrace
import AlgebraicFPP.LinearTraceProjection
import AlgebraicFPP.GeneratedAdjoint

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
open SectionNine LieAlgebra

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "B" => ℂ ⊗[ℝ] A
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (B)
variable (hp : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A)) (S : Set (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)))

variable {J V : Type} [Fintype J] [DecidableEq J] [Nonempty J]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (d : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V) (b : Basis J ℂ V)

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) g) (a : (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) → g)
  (M : MatrixRealization g J)

include hp in
/-- The determinant and the adjoint action characterize the infinitesimal
defining representation of the special linear algebra on the algebraic
closure of the graph. -/
theorem tangent_linear_graph
    (ha : letI := c; ∀ D : 𝔨, ∀ x : g, lieAction g D x = ⁅a D, x⁆)
    (hd : letI := d; ∀ D ∈ S, LinearMap.toMatrix b b (lieAction V D) = M.φ (a D))
    (E : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] coordinate S)) :
    letI := d
    let T := coordinateTangentMap (restrict S) E
    LinearMap.toMatrix b b (lieAction V T) = M.φ (a T) := by
  letI := d
  let T := coordinateTangentMap (restrict S) E
  let f : g →ₗ⁅ℂ⁆ Module.End ℂ V :=
    (Matrix.toLinAlgEquiv b).toLieEquiv.toLieHom.comp M.φ
  have hf : Function.Injective f := (Matrix.toLinAlgEquiv b).injective.comp M.injective
  have ht (D : 𝔨) (h : D ∈ S) : LinearMap.trace ℂ V (lieAction V D) = 0 := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b,hd D h,M.trace_phi]
  have h₀ := tangent_trace S d ht E
  rw [LinearMap.trace_eq_matrix_trace ℂ b] at h₀
  obtain ⟨x,hx⟩ := M.contains_trace_kernel _ h₀
  have hF (D : 𝔨) (h : D ∈ S) : lieAction V D = f (a D) := by
    change lieAction V D = Matrix.toLin b b (M.φ (a D))
    rw [← hd D h,Matrix.toLin_toMatrix]
  have he : lieAction V T = f x := by
    change lieAction V T = Matrix.toLin b b (M.φ x)
    rw [hx,Matrix.toLin_toMatrix]
  exact hx.symm.trans (congrArg M.φ (tangent_adjoint hp S c d a f hf ha hF E x he))

end ClassicalFPP.CompactFactor
