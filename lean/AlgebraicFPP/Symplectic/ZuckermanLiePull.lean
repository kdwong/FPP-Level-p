import AlgebraicFPP.Symplectic.CoordinateRestriction
import ClassicalFPP.SectionTenCoinducedTransport

/-! The right adjunction on a compact subgroup in new Lie coordinates. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionTen.Identifies
open RationalComodule SectionFour Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates A h} [Q.Presentation]
    {P' : GKCoordinates B g} [P'.Presentation] {Q' : GKCoordinates B h} [Q'.Presentation]
    {j : h ≃ₗ⁅ℂ⁆ g} (u : Identifies P Q (BialgEquiv.refl ℂ A) j) (hA : AlgebraicPointsSeparate A)
    (w : Identifies P' Q' (BialgEquiv.refl ℂ B) j) (hB : AlgebraicPointsSeparate B)

theorem pull_zuckerman {r : A →ₗ[ℂ] B}
    {M : Representations.{0} P'} {Z : Representations.{0} P} {e : Z.V →ₗ[ℂ] M.V}
    (hz : IsZuckerman r M Z e) : IsZuckerman r (w.pull hB M) (u.pull hA Z) e := by
  refine ⟨⟨fun x v ↦ hz.1.1 (j x) v,?_⟩,?_⟩
  · rw [w.coact_fixed hB M,u.coact_fixed hA Z]
    exact hz.1.2
  intro Y f hf
  have hp : IntertwinesRestriction LieHom.id r (u.inverse.pull hA Y) M f := by
    constructor
    · intro x v
      have hx := hf.1 (j.symm x) v
      change f (Y.action (j.symm x) v) = M.action (j (j.symm x)) (f v) at hx
      rw [LieEquiv.apply_symm_apply] at hx
      exact hx
    · rw [u.inverse.coact_fixed hA Y]
      have he := hf.2
      rw [w.coact_fixed hB M] at he
      exact he
  obtain ⟨a,⟨ha,he⟩,hu⟩ := hz.2 (u.inverse.pull hA Y) f hp
  have eqv (b : Y.V →ₗ[ℂ] Z.V) :
      Y.Intertwines (u.pull hA Z) b ↔ (u.inverse.pull hA Y).Intertwines Z b :=
    u.reverse_restriction hA u hA LieHom.id LieHom.id (fun _ ↦ rfl) Y Z b
  refine ⟨a,⟨(eqv a).mpr ha,he⟩,?_⟩
  intro b hb
  exact hu b ⟨(eqv b).mp hb.1,hb.2⟩

end ClassicalFPP.SectionTen.Identifies
