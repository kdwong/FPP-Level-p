import AlgebraicFPP.AngularCompact

/-! Passage through an adjacent chamber by angular multipliers. -/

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
attribute [local instance 100] LieRing.ofAssociativeRing
variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (r : A →ₐ[ℂ] B) (d : TauCeti.Comodule ℂ B W)

/-- The two varying equations are separated from the common
scalar equations and the conditions on the compact subgroup. -/
def Wall (P : GKCoordinates A g) [P.Presentation] (r : A →ₐ[ℂ] B)
    (d : TauCeti.Comodule ℂ B W) (C : Set (g × ℂ)) (L U V : g) (s : ℂ) :
    Condition P W :=
  fun X e ↦ Compact P r d X e ∧ Scalars P W C X e ∧
    Equations (X.action L) (X.action U) (X.action V) s e

variable {L U V : g} {C : Set (g × ℂ)} {D : Set ℂ} {s : ℂ}

theorem wall_forward (hU : ⁅L,U⁆ = (2 : ℂ) • U)
    (hV : ⁅L,V⁆ = -(2 : ℂ) • V)
    (hr : PreservesLine P r L) (hc : Stable L C) (F : Factors D s)
    (X : Representations.{0} P) (e : X.V →ₗ[ℂ] W) (h : Weights (X.action L) D)
    (he : Wall P r d C L U V s X e) :
    Wall P r d C L (-U) (-V) (-s) X (e.comp (h.multiplier F.value)) := by
  refine ⟨compact_multiplier r d X e h he.1 hr F.value F.even,
    scalar_multiplier X e h he.2.1 hc F.value, ?_⟩
  rw [map_neg, map_neg]
  apply Equations.change F h he.2.2
  · intro v
    have ht := LinearMap.congr_fun (congrArg X.action hU) v
    rw [LieHom.map_lie, map_smul, LinearMap.smul_apply] at ht
    change X.action L (X.action U v) - X.action U (X.action L v) = _ at ht
    exact sub_eq_iff_eq_add'.mp ht
  · intro v
    have ht := LinearMap.congr_fun (congrArg X.action hV) v
    rw [LieHom.map_lie, map_smul, LinearMap.smul_apply, neg_smul] at ht
    change X.action L (X.action V v) - X.action V (X.action L v) = _ at ht
    rw [sub_eq_add_neg (X.action V (X.action L v))]
    exact sub_eq_iff_eq_add'.mp ht

/-- At every parameter avoiding the specified exceptional weights,
one adjacent passage is reversible and preserves all morphisms. -/
theorem wall_change (hU : ⁅L,U⁆ = (2 : ℂ) • U) (hV : ⁅L,V⁆ = -(2 : ℂ) • V)
    (hr : PreservesLine P r L) (hc : Stable L C)
    (h : ∀ X : Representations.{0} P, Weights (X.action L) D)
    (hs : s ∉ exceptional D) :
    Changes (Wall P r d C L U V s) (Wall P r d C L (-U) (-V) (-s)) := by
  obtain ⟨F⟩ := factors_exist hs
  let T (X : Representations.{0} P) : X.V ≃ₗ[ℂ] X.V :=
    LinearEquiv.ofLinearMap ((h X).multiplier F.value) ((h X).multiplier F.symm.value)
      (LinearMap.ext ((h X).inv_multiplier F.value)) (LinearMap.ext ((h X).multiplier_inv F.value))
  refine ⟨T, fun X Y j hj v ↦ (h X).multiplier_natural (h Y) F.value j (hj.1 L) v, ?_⟩
  intro X e
  constructor
  · exact wall_forward r d hU hV hr hc F X e (h X)
  · intro he
    have hu : ⁅L,-U⁆ = (2 : ℂ) • (-U) := by rw [lie_neg, hU, smul_neg]
    have hv : ⁅L,-V⁆ = -(2 : ℂ) • (-V) := by rw [lie_neg, hV, smul_neg]
    have ht := wall_forward r d hu hv hr hc F.symm X _ (h X) he
    have he' : (e.comp (T X).toLinearMap).comp ((h X).multiplier F.symm.value) = e :=
      LinearMap.ext fun v ↦ congrArg e ((h X).inv_multiplier F.value v)
    rw [he', neg_neg, neg_neg, neg_neg] at ht
    exact ht

end ClassicalFPP.OrdinaryInduction.Angular
