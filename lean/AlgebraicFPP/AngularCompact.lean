import AlgebraicFPP.AngularTransport
import AlgebraicFPP.AngularEvaluation
import ClassicalFPP.PairTensor
import SharedGK.RationalRepresentations.SeparatingPoints

/-! Compact and common parabolic equations at an adjacent pair of chambers. -/

noncomputable section
open scoped Classical

namespace ClassicalFPP.OrdinaryInduction.Angular

set_option autoImplicit false
set_option maxHeartbeats 430000

open CategoryTheory Representations
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation]
  {W : Type} [AddCommGroup W] [Module ℂ W]

open RationalComodule
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (r : A →ₐ[ℂ] B) (d : TauCeti.Comodule ℂ B W)

/-- The restriction of the rational compact action to the inducing subgroup. -/
def Compact (P : GKCoordinates A g) [P.Presentation] (r : A →ₐ[ℂ] B)
    (d : TauCeti.Comodule ℂ B W) : Condition P W :=
  fun X e ↦ ∀ (p : B →ₐ[ℂ] ℂ) v, e (atPoint (p.comp r) X.coaction v) = atPoint p d (e v)

theorem compact_iff (hB : AlgebraicPointsSeparate B)
    (X : Representations.{0} P) (e : X.V →ₗ[ℂ] W) :
    Compact P r d X e ↔ d.coact.comp e = (TensorProduct.map e r.toLinearMap).comp X.coact := by
  constructor
  · intro h
    apply LinearMap.ext
    intro v
    apply tensor_eq_of_separating_functionals (fun p : B →ₐ[ℂ] ℂ ↦ p.toLinearMap) hB
    intro p
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.tensorComponent_map]
    exact (h p v).symm
  · intro h p v
    have t := congrArg (LinearMap.tensorComponent p.toLinearMap) (LinearMap.congr_fun h v)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.tensorComponent_map] at t
    exact t.symm

/-- The stabilizer may reverse the compact generator. -/
def PreservesLine (P : GKCoordinates A g) (r : A →ₐ[ℂ] B) (L : g) : Prop :=
  ∀ p : B →ₐ[ℂ] ℂ, atPoint (p.comp r) P.adjoint L = L ∨
    atPoint (p.comp r) P.adjoint L = -L

/-- The Lie algebra equations on an arbitrary set of pairs of a
generator and a prescribed scalar. -/
def Scalars (P : GKCoordinates A g) [P.Presentation] (W : Type)
    [AddCommGroup W] [Module ℂ W] (C : Set (g × ℂ)) : Condition P W :=
  fun X e ↦ ∀ Y ∈ C, ∀ v, e (X.action Y.1 v) = Y.2 • e v

def Stable (L : g) (C : Set (g × ℂ)) : Prop := ∀ Y ∈ C, (⁅L,Y.1⁆, (0 : ℂ)) ∈ C

variable {L : g} {D : Set ℂ} {C : Set (g × ℂ)}
  (X : Representations.{0} P) (e : X.V →ₗ[ℂ] W) (h : Weights (X.action L) D)

theorem compact_multiplier (hc : Compact P r d X e) (hr : PreservesLine P r L)
    (f : ℂ → ℂˣ) (hf : ∀ z, f (-z) = f z) : Compact P r d X (e.comp (h.multiplier f)) := by
  intro p v
  let u := atPoint (p.comp r) X.coaction
  have he : (∀ x, X.action L (u x) = u (X.action L x)) ∨
      (∀ x, X.action L (u x) = -u (X.action L x)) := by
    rcases hr p with hp | hp
    · left
      intro x
      unfold u
      rw [X.atPoint_action, hp]
    · right
      intro x
      unfold u
      rw [X.atPoint_action, hp, map_neg, LinearMap.neg_apply, neg_neg]
  change e (h.multiplier f (u v)) = atPoint p d (e (h.multiplier f v))
  rw [h.multiplier_even f hf u he]
  exact hc p _

theorem scalar_multiplier (hc : Scalars P W C X e) (hs : Stable L C)
    (f : ℂ → ℂˣ) : Scalars P W C X (e.comp (h.multiplier f)) := by
  let T (y : C) : Module.End ℂ X.V := X.action y.val.1 - y.val.2 • LinearMap.id
  have hall (y : C) : ∃ w : C, ∀ v, X.action L (T y v) = T y (X.action L v) + T w v := by
    refine ⟨⟨_, hs y.val y.property⟩, fun v ↦ ?_⟩
    change X.action L (X.action y.val.1 v - y.val.2 • v) =
      X.action y.val.1 (X.action L v) - y.val.2 • X.action L v +
        (X.action ⁅L,y.val.1⁆ v - (0 : ℂ) • v)
    rw [map_sub, map_smul, zero_smul, sub_zero, LieHom.map_lie]
    change _ = _ + (X.action L (X.action y.val.1 v) - X.action y.val.1 (X.action L v))
    abel
  have h₀ (y : C) (v : X.V) : e (T y v) = 0 := by
    change e (X.action y.val.1 v - y.val.2 • v) = 0
    rw [map_sub, map_smul, hc y.val y.property, sub_self]
  intro y hy v
  have h' := multiplier_annihilates h T hall h₀ f ⟨y,hy⟩ v
  change e (h.multiplier f (X.action y.1 v - y.2 • v)) = 0 at h'
  rw [map_sub, map_smul, map_sub, map_smul] at h'
  exact sub_eq_zero.mp h'

end ClassicalFPP.OrdinaryInduction.Angular
