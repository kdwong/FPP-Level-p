import SharedGK.Modules.Basic
import AlgebraicFPP.SpinCompactCocycle

/-! The operator on a missing wall is an isomorphism, by regularity in both directions. -/
noncomputable section
open CategoryTheory Representation Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 2300

namespace ClassicalFPP.SectionSeven.SignedOrder
open ClassicalFPP.SectionFour

variable {c : ℕ}
variable {A g F K : Type} [CommRing A] [HopfAlgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] [Group K] [AddCommGroup F] [Module ℂ F]
  {P : GKCoordinates A g} [P.Presentation]
  {κ : K →* WithConv (A →ₐ[ℂ] ℂ)} {δ : Representation ℂ K F}
  {S : Ray → Grade c → Representations.{0} P}


namespace CompactCoordinates
variable (D : CompactCoordinates κ δ S)
variable {e : Ray → Fin c → ℝ} (B : AlgebraicKnappSteinFamily S)
  (reg : ∀ t a b, Forward (e t) a b → B.regular t a b)


theorem reverse_regular (t : Ray) (a b : Grade c) (h : Forward (e t) a b)
    (hb : B.regular t b a) :
    ∃ L : D.W a ≃ₗ[ℂ] D.W b,
      (D.operators (e := e) B reg).operator t a b h = L.toLinearMap := by
    have ha := reg t a b h
    have e₁ : (D.transition (B.operator t b a hb)).comp (D.transition (B.operator t a b ha)) =
        LinearMap.id := by
      rw [← D.transition_comp, ← B.cocycle t a b a ha hb (B.diagonal t a),B.identity,D.transition_id]
    have e₂ : (D.transition (B.operator t a b ha)).comp (D.transition (B.operator t b a hb)) =
        LinearMap.id := by
      rw [← D.transition_comp, ← B.cocycle t b a b hb ha (B.diagonal t b),B.identity,D.transition_id]
    exact ⟨{ toLinearMap := D.transition (B.operator t a b ha)
             invFun := D.transition (B.operator t b a hb)
             left_inv := fun x ↦ LinearMap.congr_fun e₁ x
             right_inv := fun x ↦ LinearMap.congr_fun e₂ x },rfl⟩


#print axioms reverse_regular
end CompactCoordinates
end ClassicalFPP.SectionSeven.SignedOrder
