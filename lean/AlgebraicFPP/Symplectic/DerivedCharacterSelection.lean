import ClassicalFPP.RightCohomologicalSubquotientCharacter

/-! The infinitesimal character on a selected subquotient of any
object representing the specified derived Zuckerman functor. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.Representations
attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A B g h : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing h] [LieAlgebra ℂ h] {P : GKCoordinates A g} [P.Presentation]
  {Q : GKCoordinates B g} [Q.Presentation]

local notation "Zg" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g)
local notation "Zh" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ h)

theorem character_on_derived_selection
    (r : GKCoordinates.CompactRestriction P Q)
    (hp : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hq : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (hfixed : ∀ z : Zg,
      (EnvelopingCoaction.comodule P.adjoint hp).coact z.val = z.val ⊗ₜ[ℂ] (1 : A))
    {n : ℕ} {V : Representations.{u} Q} {Y N X : Representations.{u} P}
    (hY : IsDerivedZuckerman r.coordinate.toCoalgHom.toLinearMap n V Y)
    (i : N.V →ₗ[ℂ] Y.V) (q : N.V →ₗ[ℂ] X.V)
    (hi : N.Intertwines Y i) (hq' : N.Intertwines X q)
    (hin : Function.Injective i) (hon : Function.Surjective q)
    (χ : Zg →ₐ[ℂ] ℂ) (hχ : HasInfinitesimalCharacter V.action χ) :
    HasInfinitesimalCharacter X.action χ := by
  obtain ⟨e⟩ := isDerivedZuckerman_nonempty_iso hp hq r.coordinate.toCoalgHom.toLinearMap hY
  have hsub : IsSubquotient X ((zuckermanDerived hp hq
      r.coordinate.toCoalgHom.toLinearMap n).obj V) := by
    refine ⟨N,ofMap i hi ≫ e.hom,ofMap q hq',?_,hon⟩
    exact (forgetLinear.mapIso e).toLinearEquiv.injective.comp hin
  exact hsub.hasInfinitesimalCharacter
    (zuckermanDerived_hasInfinitesimalCharacter r hp hq hfixed V χ hχ n)

end ClassicalFPP.Representations
