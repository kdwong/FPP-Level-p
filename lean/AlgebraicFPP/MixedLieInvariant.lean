import AlgebraicFPP.Symplectic.ComplexMixedTrace
import AlgebraicFPP.Symplectic.TraceCoordinates

/-! Infinitesimal invariance under the parabolic trace condition. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open WithConv RationalComodule
variable {A g E : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E]
  {P : GKCoordinates A g} [R : P.Presentation] (X Y : Representations.{0} P)
  (γ : PairConjugation P) (e : X.V →ₗ[ℂ] E) (f : Y.V →ₗ[ℂ] E)
  (b : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (Λ : Module.Dual ℂ A)
local notation "C" => mixedEvaluationCoefficient γ.coordinate R.separates X.coaction Y.coaction e f b
local notation "H" => GKCoordinates.algebraicMixedEvaluationForm X Y γ.coordinate R.separates e f b Λ
variable [FiniteDimensional ℂ g] {K : Type} (p : K → WithConv (A →ₐ[ℂ] ℂ))
    (hsep : SeparatingPointFamily fun k ↦ (p k).ofConv)
    (hp : ∀ k, γ.coordinate.point (p k) = p k)
    (hl : CompactHecke.IsLeftIntegral (toConv Λ))
    (q : LieSubalgebra ℂ g) (t : CompactMultiplicity.TraceCoordinates P q)

include hsep hp hl t in
theorem mixed_lie_invariant
    (hpar : ∀ (U : q) x y,
      b (e (X.action (γ.lie U.val) x)) (f y) + b (e x) (f (Y.action U.val y)) =
        LinearMap.trace ℂ q (LieAlgebra.ad ℂ q U) * b (e x) (f y))
    (Z : g) (x : X.V) (y : Y.V) :
    (H) (X.action Z x) y = (H) x (-Y.action (γ.lie Z) y) := by
  let a := q.incl.toLinearMap.comp t.projection
  let tr := (LinearMap.trace ℂ q).comp ((LieAlgebra.ad ℂ q).toLinearMap.comp t.projection)
  have h := GKCoordinates.algebraicMixedEvaluationForm_complex_invariant X Y γ R.separates
    e f b Λ p hsep hp hl t.tangent (fun i u ↦ R.adjoint_differential (t.tangent i) u)
    a t.coefficient tr t.decompose t.trace (γ.lie Z) (fun u ↦ hpar (t.projection u)) x y
  rw [γ.involutive] at h
  rw [map_neg]
  exact eq_neg_of_add_eq_zero_left h

end ClassicalFPP.ABPTV
