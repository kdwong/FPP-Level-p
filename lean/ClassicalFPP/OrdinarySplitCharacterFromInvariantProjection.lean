import ClassicalFPP.OrdinarySplitData
import ClassicalFPP.OrdinaryHalfDensityFromTrace

/-! Continuous ordinary characters from an invariant split projection. -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace ClassicalFPP.OrdinaryInduction

attribute [local instance] LieRing.ofAssociativeRing

universe u

variable {A B g l a : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l] [AddCommGroup a] [Module ℂ a]
  {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : NormalizedData P L)

/-- A surjective projection that annihilates brackets and is fixed by the
full compact coaction produces all continuous ordinary inducing characters. -/
def splitDataOfInvariantProjection
    (π : N.parabolicData.parabolic →ₗ[ℂ] a)
    (hsurj : Function.Surjective π)
    (hbracket : ∀ (x y : N.parabolicData.parabolic), π ⁅x, y⁆ = 0)
    (hadjoint : ∀ (x : N.parabolicData.parabolic),
      π.rTensor B (N.parabolicData.parabolicPair.adjoint.coact x) =
        π x ⊗ₜ[ℂ] (1 : B))
    (hcompact : ∀ D : AlgebraicGroupLieAlgebra ℂ B,
      π (N.parabolicData.parabolicPair.inclusion D) = 0) :
    SplitData N a where
  projection := π
  projection_surjective := hsurj
  character ν := {
    value := 1
    differential := {
      toLinearMap := ν.comp π
      map_lie' := by
        intro x y
        change ν (π ⁅x, y⁆) = ⁅ν (π x), ν (π y)⁆
        rw [hbracket, map_zero]
        simp only [Ring.lie_def, mul_comm, sub_self] }
    adjoint := by
      intro x
      change (ν.comp π).rTensor B
        (N.parabolicData.parabolicPair.adjoint.coact x) =
          ν (π x) ⊗ₜ[ℂ] (1 : B)
      rw [LinearMap.rTensor_comp_apply, hadjoint]
      rfl
    tangent := by
      intro D
      have h1 : tangentFunctional B D 1 = 0 := by
        change Coalgebra.counit (R := ℂ) (D.val 1) = 0
        rw [D.val.map_one_eq_zero, map_zero]
      change ν (π (N.parabolicData.parabolicPair.inclusion D)) =
        tangentFunctional B D 1
      rw [hcompact, map_zero, h1]
  }
  compact_trivial := fun _ ↦ rfl
  differential := fun _ _ ↦ rfl

end ClassicalFPP.OrdinaryInduction
