import AlgebraicFPP.SpinChamberOperators
import ClassicalFPP.AlgebraicKnappStein

/-! The compact cocycle of an algebraic Knapp–Stein family. -/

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

/-- Coordinates for the compact multiplicities of the standard modules.
The target depends only on the chamber order. -/
structure CompactCoordinates (κ : K →* WithConv (A →ₐ[ℂ] ℂ)) (δ : Representation ℂ K F)
    (S : Ray → Grade c → Representations.{0} P) where
  W : Grade c → Type
  [add : ∀ a, AddCommGroup (W a)]
  [space : ∀ a, Module ℂ (W a)]
  [finite : ∀ a, FiniteDimensional ℂ (W a)]
  identify : ∀ t a, δ.IntertwiningMap ((pointRepresentation (S t a).coaction).comp κ) ≃ₗ[ℂ] W a

attribute [instance] CompactCoordinates.add CompactCoordinates.space CompactCoordinates.finite

namespace CompactCoordinates
open Representations
variable (D : CompactCoordinates κ δ S) {t : Ray} {a b u : Grade c}

def transition (f : S t a ⟶ S t b) : D.W a →ₗ[ℂ] D.W b :=
  (D.identify t b).toLinearMap.comp
    ((compactMultiplicityMap κ δ f).comp (D.identify t a).symm.toLinearMap)

theorem transition_id (t : Ray) (a : Grade c) :
    D.transition (t := t) (a := a) (b := a) (𝟙 (S t a)) = LinearMap.id := by
  have e : compactMultiplicityMap κ δ (𝟙 (S t a)) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    rfl
  apply LinearMap.ext
  intro x
  simp only [transition,e,LinearMap.comp_apply,LinearMap.id_apply,LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]

theorem transition_comp (f : S t a ⟶ S t u) (h : S t u ⟶ S t b) :
    D.transition (f ≫ h) = (D.transition h).comp (D.transition f) := by
  apply LinearMap.ext
  intro x
  simp only [transition,compactMultiplicityMap_comp,LinearMap.comp_apply,
    LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]

theorem transition_commutes (f : S t a ⟶ S t b) :
    (D.identify t b).toLinearMap.comp (compactMultiplicityMap κ δ f) =
      (D.transition f).comp (D.identify t a).toLinearMap := by
  apply LinearMap.ext
  intro x
  simp only [transition,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]

variable {e : Ray → Fin c → ℝ} (B : AlgebraicKnappSteinFamily S)
  (reg : ∀ t a b, Forward (e t) a b → B.regular t a b)

/-- The regular cocycle on joint modules induces the chamber cocycle.
Both directions are regular when the two orders agree. -/
def operators : Operators e where
  W := D.W
  operator t a b h := D.transition (B.operator t a b (reg t a b h))
  cocycle t a u b h₁ h₂ h₃ := by
    rw [B.cocycle t a u b (reg t a u h₁) (reg t u b h₂) (reg t a b h₃),D.transition_comp]
  same t a b h no := by
    have hb := reg t b a (fun p q hc ↦ (no q p ⟨hc.2,hc.1⟩).elim)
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

end CompactCoordinates

end ClassicalFPP.SectionSeven.SignedOrder
