import ClassicalFPP.SectionSixTwist
import ClassicalFPP.RationalFiniteDual

/-! Inner and outer realizations of the Cartan twist on the standard module. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open CategoryTheory Representations
variable {B g : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] {θ : g ≃ₗ⁅ℂ⁆ g} {X Y : Representations.{0} P}

local notation "Points" => WithConv (B →ₐ[ℂ] ℂ)

/-- Suppose a symmetry of the inducing data differs from the desired
involution by conjugation by a compact point. Removing the action of
this point gives a compact-linear map on the standard module. -/
theorem TwistInvariant.of_compact_correction
    (hB : AlgebraicPointsSeparate B) (k : Points)
    (U : X.V ≃ₗ[ℂ] X.V)
    (hk : ∀ (q : Points) (v : X.V), U (atPoint q.ofConv X.coaction v) =
      atPoint (k * q * k⁻¹).ofConv X.coaction (U v))
    (hU : ∀ x v, U (X.action (θ x) v) =
      X.action (atPoint k.ofConv P.adjoint x) (U v)) :
    TwistInvariant X θ := by
  let L : X.V ≃ₗ[ℂ] X.V :=
    { toLinearMap := atPoint k⁻¹.ofConv X.coaction
      invFun := atPoint k.ofConv X.coaction
      left_inv := fun v ↦ by
        change atPoint k.ofConv X.coaction (atPoint k⁻¹.ofConv X.coaction v) = v
        rw [← atPoint_convMul, mul_inv_cancel, atPoint_convOne]
      right_inv := fun v ↦ by
        change atPoint k⁻¹.ofConv X.coaction (atPoint k.ofConv X.coaction v) = v
        rw [← atPoint_convMul, inv_mul_cancel, atPoint_convOne] }
  refine ⟨U.trans L, ?_, ?_⟩
  · symm
    apply colinear_of_algebraicPoints (c := X.coaction) (d := X.coaction) hB
    intro p v
    let q := WithConv.toConv p
    change atPoint k⁻¹.ofConv X.coaction (U (atPoint q.ofConv X.coaction v)) =
      atPoint q.ofConv X.coaction (atPoint k⁻¹.ofConv X.coaction (U v))
    rw [hk, ← atPoint_convMul, ← atPoint_convMul, ← mul_assoc, inv_mul_cancel_left]
  · intro x v
    change atPoint k⁻¹.ofConv X.coaction (U (X.action (θ x) v)) =
      X.action x (atPoint k⁻¹.ofConv X.coaction (U v))
    rw [hU, X.atPoint_action, ← atPoint_convMul, inv_mul_cancel, atPoint_convOne]

/-- A central compact element implementing the involution suffices
for every module, regardless of irreducibility. -/
theorem TwistInvariant.of_inner (X : Representations.{0} P)
    (hB : AlgebraicPointsSeparate B) (k : Points)
    (hk : ∀ q, k * q = q * k)
    (he : ∀ x, atPoint k.ofConv P.adjoint x = θ x) :
    TwistInvariant X θ := by
  apply TwistInvariant.of_compact_correction hB k (LinearEquiv.refl ℂ X.V)
  · intro q v
    rw [hk, mul_inv_cancel_right]
    rfl
  · intro x v
    rw [he]
    rfl

end ClassicalFPP.SectionSix
