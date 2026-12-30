import AlgebraicFPP.CompactLineUniqueness
import AlgebraicFPP.SphericalDifferentiation

noncomputable section
open CategoryTheory Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A l : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A l} [R : P.Presentation]

open RationalComodule

/-- A compact fixed vector defines a map from the trivial character. -/
theorem spherical_line_map (X : Representations.{0} P)
    (u : X.V) (hu : ∀ k, X.compactAction k u = u) :
    letI : TauCeti.Comodule ℂ A ℂ := TauCeti.Comodule.trivial
    letI := X.coaction
    ∃ f : TauCeti.Comodule.Hom ℂ A ℂ X.V, f 1 = u := by
  let c : TauCeti.Comodule ℂ A ℂ := TauCeti.Comodule.trivial
  let f : ℂ →ₗ[ℂ] X.V := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight u
  have hc (k : R.K) (z : ℂ) : R.action c k z = z := by
    rw [R.action_apply]
    change LinearMap.tensorComponent (R.point k).toLinearMap (z ⊗ₜ[ℂ] (1 : A)) = z
    simp only [LinearMap.tensorComponent_tmul,AlgHom.toLinearMap_apply,map_one,one_smul]
  have h (k : R.K) (z : ℂ) : f (R.action c k z) = R.action X.coaction k (f z) := by
    rw [hc,Representations.action_coaction]
    change z • u = X.compactAction k (z • u)
    rw [map_smul,hu]
  letI := c
  letI := X.coaction
  exact ⟨⟨f,(R.colinear_iff c X.coaction f).mpr h⟩,one_smul ℂ u⟩

theorem spherical_lie (X : Representations.{0} P) (u : X.V)
    (hu : ∀ k, X.compactAction k u = u) (D : AlgebraicGroupLieAlgebra ℂ A) :
    X.lieAction (P.inclusion D) u = 0 := by
  obtain ⟨k,hk⟩ := R.onto D
  have h := fixed_lie_zero X u hu k
  rwa [← R.embedding,hk] at h

end ClassicalFPP.ABPTV
