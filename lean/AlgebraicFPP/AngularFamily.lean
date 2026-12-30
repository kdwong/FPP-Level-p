import AlgebraicFPP.AngularGeneric
import ClassicalFPP.AlgebraicKnappStein

/-! The normalized two-chamber comparison on its regular locus. -/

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

variable {M : Type} (S : M → Bool → Representations.{0} P)

def Regular (z : M) (i j : Bool) : Prop := i = j ∨ Nonempty (S z false ≅ S z true)

private def operator (z : M) :
    ∀ i j, Regular S z i j → (S z i ⟶ S z j)
  | false, false, _ => 𝟙 _
  | true, true, _ => 𝟙 _
  | false, true, h => (Classical.choice (Or.resolve_left h (by decide))).hom
  | true, false, h => (Classical.choice (Or.resolve_left h (by decide))).inv

/-- Use inverse operators in the two directions. On the diagonal
the operator is the identity also at singular parameters. -/
def twoChamberFamily : AlgebraicKnappSteinFamily S where
  regular := Regular S
  diagonal _ _ := Or.inl rfl
  operator := operator S
  identity := by
    intro z i
    cases i <;> rfl
  cocycle := by
    intro z i j k hij hjk hik
    cases i <;> cases j <;> cases k <;>
      simp only [operator, Category.id_comp, Category.comp_id, Iso.hom_inv_id, Iso.inv_hom_id]

variable [AddCommGroup M] [Module ℂ M]

theorem twoChamber_regular (h : Generic (fun z ↦ Nonempty (S z false ≅ S z true))) :
    ∃ (A : AlgebraicKnappSteinFamily S)
      (n : ℕ) (F : Fin n → Module.Dual ℂ M) (E : Fin n → Set ℂ),
      (∀ i, F i ≠ 0) ∧ (∀ i, (E i).Countable) ∧
      ∀ z, (∀ i, F i z ∉ E i) → A.regular z false true ∧ A.regular z true false := by
  obtain ⟨n,F,E,hF,hE,hs⟩ := h.finite_normals
  exact ⟨twoChamberFamily S,n,F,E,hF,hE,fun z hz ↦ ⟨Or.inr (hs z hz),Or.inr (hs z hz)⟩⟩

end ClassicalFPP.OrdinaryInduction.Angular
