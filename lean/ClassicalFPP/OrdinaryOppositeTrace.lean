import ClassicalFPP.OrdinaryCentralCharacter
import ClassicalFPP.PairHermitianDual

/-! The condition for opposite parabolic characters can be tested on a spanning family in the Levi. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing
variable {g : Type} [LieRing g] [LieAlgebra ℂ g] (H : g)
local notation "Q" => nonnegativeAdjointSubalgebra H
variable {A : Type} [CommRing A] [HopfAlgebra ℂ A] {P : GKCoordinates A g}
  (Γ : PairConjugation P)
  (hr : ∀ X ∈ nonnegativeAdjointSubalgebra H, Γ.lie X ∈ nonnegativeAdjointSubalgebra H)
  (α β : nonnegativeAdjointSubalgebra H →ₗ⁅ℂ⁆ ℂ)

local notation "σ" X:arg => (Subtype.mk (Γ.lie (Subtype.val (X : Q))) (hr _ (Subtype.property (X : Q))) : Q)

/-- The conjugate of the first differential plus the second differential
minus the modular differential. -/
def oppositeTraceDifference : (Q) →ₗ[ℂ] ℂ where
  toFun X := conj (β (σ X)) + α X - LinearMap.trace ℂ (Q) (ad ℂ (Q) X)
  map_add' := by
    intro X Y
    have h : σ (X+Y) = σ X + σ Y := Subtype.ext (map_add Γ.lie X.val Y.val)
    rw [h,map_add,map_add,map_add,map_add,map_add]
    abel
  map_smul' := by
    intro c X
    have h : σ (c • X) = conj c • σ X := Subtype.ext (map_smulₛₗ Γ.lie c X.val)
    rw [h,map_smul β,map_smul α,map_smul (ad ℂ (Q)),map_smul (LinearMap.trace ℂ (Q))]
    simp only [smul_eq_mul,map_mul,Complex.conj_conj,RingHom.id_apply,mul_sub,mul_add]

theorem oppositeTraceDifference_bracket (X Y : Q) :
    oppositeTraceDifference H Γ hr α β ⁅X,Y⁆ = 0 := by
  have h : σ ⁅X,Y⁆ = ⁅σ X,σ Y⁆ := Subtype.ext (Γ.bracket X.val Y.val)
  change conj (β (σ ⁅X,Y⁆)) + α ⁅X,Y⁆ - LinearMap.trace ℂ (Q) (ad ℂ (Q) ⁅X,Y⁆) = 0
  rw [h,β.map_lie,α.map_lie,LieHom.map_lie,LinearMap.trace_lie]
  simp [Ring.lie_def,mul_comm]

theorem oppositeTrace_of_centralizer
    (hc : ∀ X : Q, ⁅H,X.val⁆ = 0 →
      conj (β (σ X)) + α X = LinearMap.trace ℂ (Q) (ad ℂ (Q) X)) (X : Q) :
    conj (β (σ X)) + α X = LinearMap.trace ℂ (Q) (ad ℂ (Q) X) :=
  sub_eq_zero.mp (zero_on_parabolic_of_zero_on_centralizer H
    (oppositeTraceDifference H Γ hr α β) (oppositeTraceDifference_bracket H Γ hr α β)
    (fun Y hy ↦ sub_eq_zero.mpr (hc Y hy)) X)

end ClassicalFPP
