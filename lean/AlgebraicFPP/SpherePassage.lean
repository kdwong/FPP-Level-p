import AlgebraicFPP.SphereInvariant
import AlgebraicFPP.SphereReverse
import AlgebraicFPP.SphereBoost
import AlgebraicFPP.AngularOperatorGraph

/-! Passage between the two choices of positive restricted root. -/

noncomputable section
open scoped Classical

namespace ClassicalFPP.OrdinaryInduction.Angular.Sphere

set_option autoImplicit false
set_option maxHeartbeats 690000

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
open scoped TensorProduct

variable {ι : Type} [Fintype ι]



open PlaneActions
local notation "dimK" => (Fintype.card ι : ℂ)

/-- The equations for normalized evaluation along the restricted root,
with a prescribed action on the transverse rotations. -/
def Side (P : GKCoordinates A g) [P.Presentation] (r : A →ₐ[ℂ] B)
    (d : TauCeti.Comodule ℂ B W) (C : Set (g × End ℂ W))
    (F : OrthogonalFrame ι g) (R : ι → ι → End ℂ W) (t b : ℂ) : Condition P W :=
  fun X e ↦ Compact P r d X e ∧ Operators P W C X e ∧
    (F.map X.action).actions.Evaluates R t b e

variable {t a : ℂ} {D : Set ℂ}

/-- The Casimir multiplier gives a natural equivalence for all test
modules at once. -/
theorem change_side (C : Set (g × End ℂ W))
    (F : OrthogonalFrame ι g) (R : ι → ι → End ℂ W) (hb : FibreRelations R a)
    (hr : PreservesRotations P r F) (hc : ∀ i j, StableOperators (F.J i j) C)
    (h : ∀ X : Representations.{0} P, Weights (F.map X.action).actions.omega D)
    (ht : t ∉ exceptional (spectralRoot (offset dimK a) '' D)) :
    Changes (Side P r d C F R t 1) (Side P r d C F R t (-1)) := by
  obtain ⟨G⟩ := spectrumFactors_exist ht
  let T (X : Representations.{0} P) : X.V ≃ₗ[ℂ] X.V :=
    LinearEquiv.ofLinearMap ((h X).multiplier G.value) ((h X).multiplier G.symm.value)
      (LinearMap.ext ((h X).inv_multiplier G.value)) (LinearMap.ext ((h X).multiplier_inv G.value))
  refine ⟨T, fun X Y j hj v ↦ (h X).multiplier_natural (h Y) G.value j
    (omega_natural F X Y j hj.1) v, ?_⟩
  intro X e
  have he := evaluation_iff (F.map X.action).casimir_relations hb (h X) G e
  constructor
  · rintro ⟨hk,ho,hs⟩
    exact ⟨compact_multiplier r d F hr X e (h X) hk G.value,
      common_multiplier F X e (h X) ho hc G.value, he.mp hs⟩
  · rintro ⟨hk,ho,hs⟩
    have hk' := compact_multiplier r d F hr X _ (h X) hk G.symm.value
    have ho' := common_multiplier F X _ (h X) ho hc G.symm.value
    have hi : (e.comp (T X).toLinearMap).comp ((h X).multiplier G.symm.value) = e :=
      LinearMap.ext fun v ↦ congrArg e ((h X).inv_multiplier G.value v)
    rw [hi] at hk' ho'
    exact ⟨hk',ho',he.mpr hs⟩

end ClassicalFPP.OrdinaryInduction.Angular.Sphere
