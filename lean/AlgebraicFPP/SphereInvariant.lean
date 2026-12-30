import AlgebraicFPP.SphereOperators
import Mathlib.Algebra.Algebra.Bilinear

/-! Invariance of the compact Casimir under the stabilizer of the parabolic. -/

noncomputable section
open scoped Classical

namespace ClassicalFPP.OrdinaryInduction.Angular.Sphere

set_option autoImplicit false
set_option maxHeartbeats 690000

open CategoryTheory Representations
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation]
  {W : Type} [AddCommGroup W] [Module ℂ W]

open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (r : A →ₐ[ℂ] B) (d : TauCeti.Comodule ℂ B W)

open Module
open scoped TensorProduct

variable {ι : Type} [Fintype ι]



variable (F : OrthogonalFrame ι g) {D : Set ℂ}

/-- The stabilizer preserves the quadratic tensor defining the
Casimir. It may act nontrivially on the individual rotation axes. -/
def PreservesRotations (P : GKCoordinates A g) (r : A →ₐ[ℂ] B)
    (F : OrthogonalFrame ι g) : Prop :=
  ∀ p : B →ₐ[ℂ] ℂ,
    ∑ i, ∑ j, (atPoint (p.comp r) P.adjoint (F.J i j)) ⊗ₜ[ℂ]
      (atPoint (p.comp r) P.adjoint (F.J i j)) =
    ∑ i, ∑ j, (F.J i j) ⊗ₜ[ℂ] (F.J i j)

theorem omega_invariant (hr : PreservesRotations P r F) (X : Representations.{0} P)
    (p : B →ₐ[ℂ] ℂ) (x : X.V) :
    atPoint (p.comp r) X.coaction ((F.map X.action).actions.omega x) =
    (F.map X.action).actions.omega (atPoint (p.comp r) X.coaction x) := by
  let u := atPoint (p.comp r) X.coaction
  let π := X.action.toLinearMap
  let m := (LinearMap.mul' ℂ (End ℂ X.V)).comp (TensorProduct.map π π)
  have hh (Y : g) : m (Y ⊗ₜ[ℂ] Y) = X.action Y * X.action Y := rfl
  have he := congrArg m (hr p)
  simp only [map_sum,hh] at he
  have hv := LinearMap.congr_fun he (u x)
  simp only [LinearMap.sum_apply,Module.End.mul_apply] at hv
  rw [omega_apply, omega_apply, map_smul]
  simp_rw [map_sum, X.atPoint_action]
  exact congrArg (fun v : X.V ↦ -(1/2 : ℂ) • v) hv

theorem compact_multiplier (hr : PreservesRotations P r F)
    (X : Representations.{0} P) (e : X.V →ₗ[ℂ] W)
    (h : Weights (F.map X.action).actions.omega D) (hc : Compact P r d X e)
    (f : ℂ → ℂˣ) : Compact P r d X (e.comp (h.multiplier f)) := by
  intro p x
  let u := atPoint (p.comp r) X.coaction
  change e (h.multiplier f (u x)) = atPoint p d (e (h.multiplier f x))
  rw [← h.multiplier_natural h f u (omega_invariant r F hr X p) x]
  exact hc p _

end ClassicalFPP.OrdinaryInduction.Angular.Sphere
