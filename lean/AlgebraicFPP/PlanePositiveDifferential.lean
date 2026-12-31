import SharedGK.Modules.Basic
import AlgebraicFPP.PlanePositiveTangent
import AlgebraicFPP.PlaneOrientationFull

/-! Differentiation of an equivariant map on a compact subgroup. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open Representations RationalComodule OrdinaryInduction SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A B g m : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {P : GKCoordinates A g} [hP : P.Presentation] {M : GKCoordinates B m} [hM : M.Presentation]


namespace ParityTensor

variable {C : Type} [CommRing C] [HopfAlgebra ℂ C]
    (w : A →ₐc[ℂ] C) (b : B →ₐc[ℂ] C) (hs : AlgebraicPointsSeparate C)
    (Y : Representations.{0} P) (X : Representations.{0} M)
local notation "pt" f:arg => pointPullback (F := ℂ) f
local notation "G" D:arg => WithConv (D →ₐ[ℂ] ℂ)
open TauCeti.Comodule


variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (u : g →ₗ⁅ℂ⁆ m)
    (h₀ : ∀ D, M.inclusion (coordinateTangentMap b D) = u (P.inclusion (coordinateTangentMap w D)))
    (ha : ∀ c : G C, ∀ z, atPoint ((pt b) c).ofConv M.adjoint (u z) =
      u (atPoint ((pt w) c).ofConv P.adjoint z))
    (hw : Function.Surjective (coordinateTangentMap w))
    (f : X.V →ₗ[ℂ] Y.V ⊗[ℂ] W)
    (hf : ∀ c : G C, ∀ x, f (atPoint ((pt b) c).ofConv X.coaction x) =
      (atPoint ((pt w) c).ofConv Y.coaction).rTensor W (f x))
    (e : Y.V →ₗ[ℂ] V)
    (hd : ∀ y, (∀ c : G C, e (atPoint ((pt w) c).ofConv Y.coaction y) = 0) → y = 0)
    {q : LieSubalgebra ℂ g} (hq : q.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (he : ∀ z : q, ∀ x, e.rTensor W (f (X.action (u z.val) x)) =
      e.rTensor W ((Y.action z.val).rTensor W (f x)))

include h₀ ha hw hf hd hq he hs in
theorem positive_differential (z : g) (x : X.V) :
    f (X.action (u z) x) = (Y.action z).rTensor W (f x) := by
  have h (t : g) (x : X.V) :
      e.rTensor W (f (X.action (u t) x)) = e.rTensor W ((Y.action t).rTensor W (f x)) := by
    obtain ⟨a,h₁,_,⟨D,rfl⟩,rfl⟩ := Submodule.mem_sup.mp
      (show t ∈ q.toSubmodule ⊔ P.inclusion.range.toSubmodule by rw [hq];trivial)
    obtain ⟨D,rfl⟩ := hw D
    change a ∈ q at h₁
    simp only [map_add,LinearMap.add_apply,LinearMap.rTensor_add,he ⟨a,h₁⟩]
    have h' := along_positive w b hs Y X f hf D x
    rw [h₀] at h'
    exact congrArg (_ + ·) (congrArg (e.rTensor W) h')
  apply sub_eq_zero.mp
  apply tensor_separates (ψ := (1 : (G C) →* ℤˣ))
    (σ := (pointRepresentation Y.coaction).comp (pt w)) e
    (fun y hy ↦ hd y (fun c ↦ hy c rfl))
  intro c _
  change e.rTensor W ((atPoint ((pt w) c).ofConv Y.coaction).rTensor W _) = 0
  have hh : (atPoint ((pt w) c).ofConv Y.coaction).comp (Y.action z) =
      (Y.action (atPoint ((pt w) c).ofConv P.adjoint z)).comp (atPoint ((pt w) c).ofConv Y.coaction) :=
    LinearMap.ext (fun y ↦ Y.atPoint_action _ z y)
  rw [map_sub,← hf,X.atPoint_action,ha,← LinearMap.rTensor_comp_apply,hh,
      LinearMap.rTensor_comp,LinearMap.comp_apply,← hf,map_sub,h,sub_self]

#print axioms positive_differential
end ParityTensor
end ClassicalFPP.SectionSeven
