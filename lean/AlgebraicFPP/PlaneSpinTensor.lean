import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneTensorReversal

/-! Restriction of discrete plane tensors to the inducing group with the fixed spin factor. -/
noncomputable section
open Module Representation ClassicalFPP.SpinClifford
open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

namespace PlaneTensor
open SectionFour.RealPlane OrdinaryInduction
open SectionNine.TypeBD.Matrices.PlaneSigns
variable {r : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
  {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates B l} [ρ : P.Presentation] {Z : Representations.{0} P}
  {k : Fin r → ℕ} {p : Fin r → l →ₗ⁅ℂ⁆ planeLie}
  {c : Fin r → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B}
  {χ : GroupLike ℂ B} (T : DiscretePlaneTensorRealization Z k p c χ)

variable {A m : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing m] [LieAlgebra ℂ m]
    {M : GKCoordinates A m} [M.Presentation] (X : Representations.{0} M)
    (rot : Fin r → AlgebraicGroupLieAlgebra ℂ A)
    {G : Type} [Group G] (δ : Representation ℂ G W)
    (f : X.V →ₗ[ℂ] Z.V ⊗[ℂ] W)

/-- Equivariance of the tensor inclusion for plane rotations, simultaneous
reflections and the residual compact group. -/
structure Restricts : Prop where
  inj : Function.Injective f
  turn : ∀ i, ∃ H : l, (∀ j, p j H = if j = i then (2:ℂ) • planeH else 0) ∧
    ∀ u, f (X.action (M.inclusion (rot i)) u) = (Z.action H).rTensor W (f u)
  reflections : ∀ a : Fin r → ℤˣ, (∏ i, a i) = 1 →
    ∃ (s : A →ₐ[ℂ] ℂ) (q : B →ₐ[ℂ] ℂ), (∀ i, q (c i planeOrthogonalGenericMatrix.det) = (a i).val) ∧
      ∀ u, f (atPoint s X.coaction u) = (atPoint q Z.coaction).rTensor W (f u)
  spin : ∀ g : G, ∃ s : WithConv (A →ₐ[ℂ] ℂ),
    (∀ i, conjugateTangent s (rot i) = rot i) ∧
    ∀ u, f (atPoint s.ofConv X.coaction u) = (δ g).lTensor Z.V (f u)

include T in
def strings (hk : ∀ i, 0 < k i) (h : Restricts (p := p) (c := c) X rot δ f) :
    CircleStrings k rot X.coaction δ where
  pr a n := (entry T.basis (index a n)).comp f
  separate z hz := by
    apply h.inj
    rw [map_zero]
    apply ext T.basis
    intro u
    obtain ⟨a,n,rfl⟩ := index_onto u
    exact hz a n
  weight i a n z := by
    obtain ⟨H,hH,ht⟩ := h.turn i
    have he : rowAction X.coaction (tangentFunctional A (rot i)) z =
        X.action (M.inclusion (rot i)) z := (LinearMap.congr_fun (X.differential (rot i)) z).symm
    rw [he,LinearMap.comp_apply,LinearMap.comp_apply,ht,rotate_entry T H i hH]
  reverse a ha := by
    obtain ⟨s,q,hq,hf⟩ := h.reflections a ha
    obtain ⟨D,hd⟩ := reversal (W := W) T hk q a hq
    exact ⟨s,D,fun z ↦ by rw [LinearMap.comp_apply,LinearMap.comp_apply,hf,←hd]⟩
  residual g := by
    obtain ⟨s,hs,hf⟩ := h.spin g
    exact ⟨s,hs,fun z ↦ by rw [LinearMap.comp_apply,LinearMap.comp_apply,hf,entry_right]⟩

#print axioms strings
end PlaneTensor
end ClassicalFPP.SectionSeven
