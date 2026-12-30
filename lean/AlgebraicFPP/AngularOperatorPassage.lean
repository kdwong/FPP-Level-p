import AlgebraicFPP.AngularOperators
import AlgebraicFPP.AngularGeneric

/-! Adjacent changes of parabolic with an arbitrary common Levi action. -/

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

open Module

variable {L U V : g} {D : Set ℂ} {s : ℂ}

private def augmented (P : GKCoordinates A g) [P.Presentation] (r : A →ₐ[ℂ] B)
    (d : TauCeti.Comodule ℂ B W) (C : Set (g × End ℂ W)) (L U V : g) (s : ℂ) :
    Condition P W :=
  fun X e ↦ Wall P r d ∅ L U V s X e ∧ Operators P W C X e

private theorem augmented_change (C : Set (g × End ℂ W))
    (hU : ⁅L,U⁆ = (2 : ℂ) • U) (hV : ⁅L,V⁆ = -(2 : ℂ) • V)
    (hr : PreservesLine P r L) (hc : StableOperators L C)
    (h : ∀ X : Representations.{0} P, Weights (X.action L) D)
    (hs : s ∉ exceptional D) :
    Changes (augmented P r d C L U V s) (augmented P r d C L (-U) (-V) (-s)) := by
  have h₀ : Stable L ∅ := fun _ hx ↦ False.elim hx
  obtain ⟨F⟩ := factors_exist hs
  let T (X : Representations.{0} P) : X.V ≃ₗ[ℂ] X.V :=
    LinearEquiv.ofLinearMap ((h X).multiplier F.value) ((h X).multiplier F.symm.value)
      (LinearMap.ext ((h X).inv_multiplier F.value)) (LinearMap.ext ((h X).multiplier_inv F.value))
  refine ⟨T, fun X Y j hj v ↦ (h X).multiplier_natural (h Y) F.value j (hj.1 L) v, ?_⟩
  intro X e
  constructor
  · rintro ⟨hw,ho⟩
    exact ⟨wall_forward r d hU hV hr h₀ F X e (h X) hw,
      operators_multiplier X e (h X) ho hc F.value⟩
  · rintro ⟨hw,ho⟩
    have hu : ⁅L,-U⁆ = (2 : ℂ) • (-U) := by rw [lie_neg, hU, smul_neg]
    have hv : ⁅L,-V⁆ = -(2 : ℂ) • (-V) := by rw [lie_neg, hV, smul_neg]
    have ht := wall_forward r d hu hv hr h₀ F.symm X _ (h X) hw
    have hm := operators_multiplier X _ (h X) ho hc F.symm.value
    have he' : (e.comp (T X).toLinearMap).comp ((h X).multiplier F.symm.value) = e :=
      LinearMap.ext fun v ↦ congrArg e ((h X).inv_multiplier F.value v)
    rw [he', neg_neg, neg_neg, neg_neg] at ht
    rw [he'] at hm
    exact ⟨ht,hm⟩

/-- The compact equivariance and the common operator equations are
supplemented by the infinitesimal equations for a rank one factor. -/
def OperatorSide (P : GKCoordinates A g) [P.Presentation] (r : A →ₐ[ℂ] B)
    (d : TauCeti.Comodule ℂ B W) (C : Set (g × End ℂ W)) (H E : g) (s : ℂ) :
    Condition P W :=
  fun X e ↦ Side P r d ∅ H E s X e ∧ Operators P W C X e

theorem operator_change (C : Set (g × End ℂ W)) (H E F : g) (s : ℂ)
    (ht : IsSl2Triple H E F) (hr : PreservesLine P r (angular E F))
    (hc : StableOperators (angular E F) C)
    (D : Set ℂ) (hw : ∀ X : Representations.{0} P, Weights (X.action (angular E F)) D)
    (hs : s ∉ exceptional D) :
    Changes (OperatorSide P r d C H E s) (OperatorSide P r d C (-H) (-F) (-s)) := by
  obtain ⟨hu,hv⟩ := angular_brackets ht
  refine Changes.trans ?_ ((augmented_change r d C hu hv hr hc hw hs).trans ?_)
  · apply Changes.of_iff
    intro X e
    unfold OperatorSide augmented
    rw [side_iff_wall r d ∅ H E F s]
  · apply Changes.of_iff
    intro X e
    have h₁ : angular (-F) (-E) = angular E F := by rw [angular, angular, neg_sub_neg]
    have h₂ : raising (-H) (-F) (-E) = -raising H E F := by unfold raising; module
    have h₃ : lowering (-H) (-F) (-E) = -lowering H E F := by unfold lowering; module
    unfold OperatorSide augmented
    rw [side_iff_wall r d ∅ (-H) (-F) (-E) (-s), h₁, h₂, h₃]

/-- The common operators can themselves depend on the induction
parameter, since inversion uses only the moving rank one equations. -/
theorem generic_operator_change {M : Type} [AddCommGroup M] [Module ℂ M]
    (C : M → Set (g × End ℂ W)) (H E F : g) (f : Dual ℂ M) (a : ℂ)
    (ht : IsSl2Triple H E F) (hr : PreservesLine P r (angular E F))
    (hc : ∀ z, StableOperators (angular E F) (C z)) (hf : f ≠ 0)
    (D : Set ℂ) (hd : D.Countable)
    (hw : ∀ X : Representations.{0} P, Weights (X.action (angular E F)) D) :
    Generic (fun z ↦ Changes (OperatorSide P r d (C z) H E (f z + a))
      (OperatorSide P r d (C z) (-H) (-F) (-(f z + a)))) :=
  (generic_angular f hf a D hd).mono fun z hz ↦
    operator_change r d (C z) H E F _ ht hr (hc z) D hw hz

end ClassicalFPP.OrdinaryInduction.Angular
