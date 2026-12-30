import ClassicalFPP.RationalFixedLieAction
import ClassicalFPP.ZuckermanComplex

/-! The action of a fixed central Lie element on a right adjoint. -/
noncomputable section
open CategoryTheory
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open Representations

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
namespace Representations
open OrdinaryInduction
attribute [local instance 100] LieRing.ofAssociativeRing
variable {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B h} [Q.Presentation]

/-- Scalar action of a compact-fixed central Lie element passes through
a right adjunction to restriction. The proof uses uniqueness
of a lift of the zero map. -/
theorem scalar_of_counit (j : h →ₗ⁅ℂ⁆ g) (r : A →ₗ[ℂ] B)
    (X : Representations.{0} P) (Y : Representations.{0} Q) (e : X.V →ₗ[ℂ] Y.V)
    (he : IntertwinesRestriction j r X Y e)
    (hu : ∀ (N : Representations.{0} P) (f : N.V →ₗ[ℂ] Y.V),
      IntertwinesRestriction j r N Y f →
      ∃! F : N.V →ₗ[ℂ] X.V, N.Intertwines X F ∧ e.comp F = f)
    (z : h) (hz : ∀ x : g, ⁅j z,x⁆ = 0)
    (hk : P.adjoint.coact (j z) = j z ⊗ₜ[ℂ] (1 : A))
    (t : ℂ) (ht : ∀ y, Y.action z y = t • y) :
    ∀ v, X.action (j z) v = t • v := by
  let F := X.action (j z) - t • LinearMap.id
  have hF : X.Intertwines X F := by
    letI := X.coaction
    refine ⟨?_,(fixedActionShiftHom X (j z) hk t).map_coact.symm⟩
    intro x v
    have h := X.action.map_lie (j z) x
    rw [hz,map_zero,Ring.lie_def,eq_comm,sub_eq_zero] at h
    have hv : X.action (j z) (X.action x v) = X.action x (X.action (j z) v) :=
      LinearMap.congr_fun h v
    change X.action (j z) (X.action x v) - t • X.action x v =
      X.action x (X.action (j z) v - t • v)
    rw [hv,map_sub,map_smul]
  have h0 : e.comp F = 0 := by
    apply LinearMap.ext
    intro v
    change e (X.action (j z) v - t • v) = 0
    rw [map_sub,map_smul,he.1,ht,sub_self]
  have hz' : IntertwinesRestriction j r X Y 0 := ⟨fun x v ↦ (map_zero (Y.action x)).symm,by simp⟩
  have h : F = 0 := (hu X 0 hz').unique ⟨hF,h0⟩
    ⟨intertwines_zero X X,LinearMap.comp_zero _⟩
  intro v
  exact sub_eq_zero.mp (LinearMap.congr_fun h v)

end Representations

end ClassicalFPP
