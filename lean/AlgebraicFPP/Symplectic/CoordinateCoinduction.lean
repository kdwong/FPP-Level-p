import AlgebraicFPP.Symplectic.CoordinateRestriction

/-! Algebraic coinduction under a change of coordinates. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1180000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionTen
open RationalComodule SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B h} [Q.Presentation]
  {a : A ≃ₐc[ℂ] B} {j : h ≃ₗ⁅ℂ⁆ g}
namespace Identifies
variable (u : Identifies P Q a j) (hB : AlgebraicPointsSeparate B)

open Representations

variable {l m : Type} [LieRing l] [LieAlgebra ℂ l] [LieRing m] [LieAlgebra ℂ m]
  {P₀ : GKCoordinates A l} [P₀.Presentation] {Q₀ : GKCoordinates B m} [Q₀.Presentation]
  {j₀ : m ≃ₗ⁅ℂ⁆ l} (u₀ : Identifies P₀ Q₀ a j₀) (hA : AlgebraicPointsSeparate A)
  (f : l →ₗ⁅ℂ⁆ g) (k : m →ₗ⁅ℂ⁆ h)
  (he : ∀ x, j (k x) = f (j₀ x))


include hA he in
/-- The evaluation map of coinduction has the same universal property
after simultaneous changes of the compact and the Lie coordinates.
All modules and all morphisms carry both algebraic actions. -/
theorem pull_coinduced {Z : Representations.{0} P₀} {M : Representations.{0} P}
    (hM : IsCoinduced f Z M) :
    IsCoinduced k (u₀.pull hB Z) (u.pull hB M) := by
  obtain ⟨d,hd,lift⟩ := hM
  refine ⟨d,u.pull_counit hB u₀ f k he d hd,?_⟩
  intro Y b hb
  have hb' := (u.reverse_restriction hB u₀ hA f k he Y Z b).mp hb
  obtain ⟨c,⟨hc,hec⟩,hu⟩ := lift (u.reverse.pull hA Y) b hb'
  have eqv (e : Y.V →ₗ[ℂ] M.V) :
      Y.Intertwines (u.pull hB M) e ↔ (u.reverse.pull hA Y).Intertwines M e :=
    u.reverse_restriction hB u hA LieHom.id LieHom.id (fun _ ↦ rfl) Y M e
  refine ⟨c,⟨(eqv c).mpr hc,hec⟩,?_⟩
  intro e he'
  exact hu e ⟨(eqv e).mp he'.1,he'.2⟩

end Identifies
end ClassicalFPP.SectionTen
