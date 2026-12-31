import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneColumnMatrix

/-! Subspaces for a connected compact action and restriction to a subgroup. -/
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
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A : Type} [CommRing A] [HopfAlgebra ℂ A]
    (c : TauCeti.Comodule ℂ A (I → ℂ))
local notation "G" => WithConv (A →ₐ[ℂ] ℂ)
local notation "𝔞" => AlgebraicGroupLieAlgebra ℂ A
local notation "M" => Matrix I I ℂ

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B] (r : A →ₐc[ℂ] B)

theorem array_pull (p : WithConv (B →ₐ[ℂ] ℂ)) :
    array (corestrictRationalComodule r.toCoalgHom c) p =
      array c (pointPullback r p) := by
  apply (Matrix.toLin' (R := ℂ)).injective
  apply LinearMap.ext
  intro x
  simp only [Matrix.toLin'_apply,array_apply]
  exact SectionFour.pairCoordinate_corestrict_atPoint r c p.ofConv _

theorem deriv_pull (D : AlgebraicGroupLieAlgebra ℂ B) :
    deriv (corestrictRationalComodule r.toCoalgHom c) D =
      deriv c (coordinateTangentMap r D) := by
  apply (Matrix.toLin' (R := ℂ)).injective
  apply LinearMap.ext
  intro x
  simp only [Matrix.toLin'_apply,deriv_apply]
  change _ = LinearMap.tensorComponent (tangentFunctional A _) (c.coact x)
  rw [coordinateTangentMap_functional]
  exact corestrict_coactComponent r.toCoalgHom c (tangentFunctional B D) _

variable [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A)]
    (hs : AlgebraicPointsSeparate A) (hc : ∀ x : A, x*x = x → x = 0 ∨ x = 1)

include hs hc in
theorem columns (E : Matrix I J ℂ) (hE : Eᵀ * E = 1)
    (M₀ : (𝔞) → Matrix J J ℂ)
    (h : ∀ D, deriv c D * E = E * M₀ D) :
    ∃ d : TauCeti.Comodule ℂ A (J → ℂ), ∀ D, deriv d D = M₀ D := by
  let := c
  let f : (J → ℂ) →ₗ[ℂ] (I → ℂ) := E.mulVecLin
  have hi : Function.Injective f := by
    intro x y hx
    have e := congrArg (fun v ↦ Eᵀ *ᵥ v) hx
    change Eᵀ *ᵥ (E *ᵥ x) = Eᵀ *ᵥ (E *ᵥ y) at e
    rwa [mulVec_mulVec,mulVec_mulVec,hE,one_mulVec,one_mulVec] at e
  have he (D : 𝔞) (v : J → ℂ) : lieAction (I → ℂ) D (f v) = f (M₀ D *ᵥ v) := by
    rw [←deriv_apply c]
    change deriv c D *ᵥ (E *ᵥ v) = E *ᵥ _
    rw [mulVec_mulVec,mulVec_mulVec,h]
  let S := LinearMap.range f
  have ht (D : 𝔞) (x : I → ℂ) (hx : x ∈ S) : lieAction (I → ℂ) D x ∈ S := by
    obtain ⟨y,rfl⟩ := hx
    exact ⟨_,(he D y).symm⟩
  let N := lieStableSubcomoduleOfConnected hs hc S ht
  let : TauCeti.Comodule ℂ A S := N.instComodule
  let e : (J → ℂ) ≃ₗ[ℂ] S := LinearEquiv.ofInjective f hi
  let d := transport N.instComodule e
  let := d
  refine ⟨d,fun D ↦ ?_⟩
  apply (Matrix.toLin' (R := ℂ)).injective
  apply LinearMap.ext
  intro x
  rw [Matrix.toLin'_apply,deriv_apply]
  apply hi
  have h₁ : e (lieAction (J → ℂ) D x) = lieAction S D (e x) :=
    (differential_natural D (transportHom N.instComodule e) x).symm
  have h₂ : lieAction (I → ℂ) D (f x) = S.subtype (lieAction S D (e x)) :=
    differential_natural D N.subtype (e x)
  exact (congrArg S.subtype h₁).trans (h₂.symm.trans (he D x))

#print axioms columns
end ClassicalFPP.OrdinaryGrading.PlaneRotation
