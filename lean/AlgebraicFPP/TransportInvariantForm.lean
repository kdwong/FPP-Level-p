import SharedGK.Modules.Basic
import AlgebraicFPP.TransportCoactionIdentity
import AlgebraicFPP.HCForms

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule RationalComodule SectionTen TauCeti.Comodule
open scoped Classical

namespace SectionTen.Identifies
open ABPTV Langlands.HarishChandra
variable {A g h : Type} [CommRing A] [HopfAlgebra ℝ A] 
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  {P : CartanPair A g} {Q : CartanPair A h}
  [rP : P.pairCoordinates.Presentation] [rQ : Q.pairCoordinates.Presentation]
  {j : (ℂ ⊗[ℝ] h) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] g)}
  (i : Identifies P.pairCoordinates Q.pairCoordinates (BialgEquiv.refl ℂ (ℂ ⊗[ℝ] A)) j)

variable (X : HC.{0} rP.pair)

theorem pullHC_realPoint (k : A →ₐ[ℝ] ℝ) :
    actAtRealPoint rQ (i.pullHC rQ.separates X) k = actAtRealPoint rP X k := by
  unfold actAtRealPoint
  rw [i.pullHC_same]

/-- For a real change of Lie coordinates, the original form is invariant
for the new actions. Its underlying sesquilinear pairing is unchanged. -/
def pullHC_form (hr : ∀ y : h, ∃ x : g, j (1 ⊗ₜ[ℝ] y) = 1 ⊗ₜ[ℝ] x)
    (b : InvariantHermitianForm rP X) :
    InvariantHermitianForm rQ (i.pullHC rQ.separates X) := by
  refine ⟨b.val,b.property.1,?_,?_⟩
  · intro k v w
    rw [i.pullHC_realPoint]
    exact b.property.2.1 k v w
  · intro y v w
    obtain ⟨x,hx⟩ := hr y
    change b.val (X.obj.lieAction (j (1 ⊗ₜ[ℝ] y)) v) w +
      b.val v (X.obj.lieAction (j (1 ⊗ₜ[ℝ] y)) w) = 0
    rw [hx]
    exact b.property.2.2 x v w

end SectionTen.Identifies
end ClassicalFPP
