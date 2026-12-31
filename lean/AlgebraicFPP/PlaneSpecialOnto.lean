import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRotatePoint
import AlgebraicFPP.PlaneDiagonalFaithful

/-! The paired representation maps onto the special orthogonal group. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open scoped Matrix Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 520000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading.PlaneRotation
open RationalComodule Matrix WithConv
attribute [local instance 100] LieRing.ofAssociativeRing
variable {V : Type} [AddCommGroup V] [Module ℂ V]

open SectionSeven.Axes
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

variable {A : Type} [CommRing A] [HopfAlgebra ℂ A] [TauCeti.Comodule ℂ A V]
local notation "G" => WithConv (A →ₐ[ℂ] ℂ)
local notation "𝔞" => AlgebraicGroupLieAlgebra ℂ A

theorem special_onto (e : (I → ℂ) ≃ₗ[ℂ] V)
    (P : (G) →* (M))
    (hp : ∀ p x, atPoint p.ofConv inferInstance (e x) = e (P p *ᵥ x))
    (ho : ∀ p, (P p)ᵀ * P p = 1)
    (hd : ∀ p, (P p).det = 1)
    (L : (𝔞) →ₗ⁅ℂ⁆ (M)) (hi : Function.Injective L)
    (hL : ∀ D x, lieAction V D (e x) = e (L D *ᵥ x))
    (hs : ∀ X : M, Xᵀ = -X → ∃ D, L D = X)
    (X : M) (hx : Xᵀ * X = 1) (hxd : X.det = 1) : ∃ p, P p = X := by
  have hi' : Function.Injective (lieAction (B := A) V) := by
    intro D E h
    apply hi
    apply (Matrix.toLin' (R := ℂ)).injective
    apply LinearMap.ext
    intro v
    apply e.injective
    change e (L D *ᵥ v) = e (L E *ᵥ v)
    rw [← hL,← hL,h]
  let B : M → Prop := fun Y ↦ ∃ p, P p * X = Y
  suffices hB : B 1 by
    obtain ⟨p,he⟩ := hB
    refine ⟨p⁻¹,?_⟩
    calc
      P p⁻¹ = P p⁻¹ * (P p * X) := by rw [he, Matrix.mul_one]
      _ = X := by rw [←Matrix.mul_assoc,←map_mul,inv_mul_cancel,map_one,Matrix.one_mul]
  apply generation (B := B) _ _ _ ⟨_,1,rfl⟩
  · rintro _ ⟨p,rfl⟩
    rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (P p)ᵀ,ho,one_mul,hx]
  · rintro _ ⟨p,rfl⟩
    rw [det_mul,hd,hxd,one_mul]
  rintro _ ⟨p,rfl⟩ i j hij a b hr
  obtain ⟨D,hD⟩ := hs (Complex.I • skewUnit i j) (by rw [transpose_smul,skewUnit_transpose,smul_neg])
  obtain ⟨q,hq⟩ := rotates e hi' P hp hij D (fun x ↦ by rw [hL,hD];rfl) a b hr
  exact ⟨_,⟨q*p,by rw [map_mul,Matrix.mul_assoc]⟩,hq (P p * X)⟩

#print axioms special_onto
end ClassicalFPP.OrdinaryGrading.PlaneRotation
