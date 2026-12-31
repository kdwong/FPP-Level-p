import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCompactSquare
import AlgebraicFPP.PlaneOrientationFull

/-! The compact map into an induced tensor product intertwines the
Lie action once its evaluation does so on the parabolic. -/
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
variable {J : Type} [Group J] (p : J →* WithConv (A →ₐ[ℂ] ℂ))
    (hp : SeparatingPointFamily fun a ↦ (p a).ofConv)
    (X Y : Representations.{0} P)
    {V : Type} [AddCommGroup V] [Module ℂ V] (e : Y.V →ₗ[ℂ] V)
    (hd : ∀ y, (∀ c, e (atPoint (p c).ofConv Y.coaction y) = 0) → y = 0)
    {q : LieSubalgebra ℂ g} (hs : q.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)

include hp in
theorem tangent (f : X.V →ₗ[ℂ] Y.V)
    (hf : ∀ c x, f (atPoint (p c).ofConv X.coaction x) = atPoint (p c).ofConv Y.coaction (f x))
    (z : AlgebraicGroupLieAlgebra ℂ A) (x : X.V) :
    f (X.action (P.inclusion z) x) = Y.action (P.inclusion z) (f x) := by
  let _ := X.coaction
  let _ := Y.coaction
  let F : TauCeti.Comodule.Hom ℂ A X.V Y.V :=
    ⟨f,colinear_of_separatingPoints _ hp (c := X.coaction) (d := Y.coaction) f hf⟩
  rw [X.differential,Y.differential]
  exact (differential_natural z F x).symm

include hp hd hs in
theorem differential (f : X.V →ₗ[ℂ] Y.V)
    (hf : ∀ c x, f (atPoint (p c).ofConv X.coaction x) = atPoint (p c).ofConv Y.coaction (f x))
    (hq : ∀ z : q, ∀ x, e (f (X.action z.val x)) = e (Y.action z.val (f x))) (z : g) (x : X.V) :
    f (X.action z x) = Y.action z (f x) := by
  have h (w : g) (u : X.V) : e (f (X.action w u)) = e (Y.action w (f u)) := by
    obtain ⟨a,ha,_,⟨b,rfl⟩,rfl⟩ := Submodule.mem_sup.mp
      (show w ∈ q.toSubmodule ⊔ P.inclusion.range.toSubmodule by rw [hs];trivial)
    change a ∈ q at ha
    simp only [map_add,LinearMap.add_apply,hq ⟨a,ha⟩]
    exact congrArg (_ + ·) (congrArg e (tangent p hp X Y f hf b u))
  apply sub_eq_zero.mp
  apply hd
  intro c
  rw [map_sub,map_sub,← hf,X.atPoint_action,Y.atPoint_action,← hf,h,sub_self]

#print axioms differential
end ParityTensor
end ClassicalFPP.SectionSeven
