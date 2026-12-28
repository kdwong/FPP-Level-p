import ClassicalFPP.FiniteSimpleCentralCharacter
import ClassicalFPP.HarishChandraSubquotients

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.Representations

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {B g : Type*} [CommRing B] [Bialgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] (Y : Representations.{u} P) [FiniteDimensional ℂ Y.V]

/-- A finite-dimensional irreducible Lie module has a scalar action of
the centre of its enveloping algebra. -/
theorem exists_centralCharacter_of_lieIrreducible
    (hY : let _ := LieRingModule.compLieHom Y.V Y.action
      let _ := LieModule.compLieHom Y.V Y.action
      LieModule.IsIrreducible ℂ g Y.V) :
    ∃ χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g) →ₐ[ℂ] ℂ,
      ∀ z v, (UniversalEnvelopingAlgebra.lift ℂ Y.action) z.val v = χ z • v := by
  let U := UniversalEnvelopingAlgebra ℂ g
  letI : LieRingModule g Y.V := LieRingModule.compLieHom _ Y.action
  letI : LieModule ℂ g Y.V := LieModule.compLieHom _ Y.action
  letI : Module U Y.V := Y.envelopingModule
  letI : IsScalarTower ℂ U Y.V := IsScalarTower.of_algebraMap_smul (by
    intro c v
    change (UniversalEnvelopingAlgebra.lift ℂ Y.action) (algebraMap ℂ U c) v = c • v
    rw [(UniversalEnvelopingAlgebra.lift ℂ Y.action).commutes]
    rfl)
  letI : SMulCommClass U ℂ Y.V := ⟨fun z c v ↦
    ((UniversalEnvelopingAlgebra.lift ℂ Y.action) z).map_smul c v⟩
  have hι (x : g) (v : Y.V) : UniversalEnvelopingAlgebra.ι ℂ x • v = ⁅x, v⁆ := by
    change (UniversalEnvelopingAlgebra.lift ℂ Y.action) (UniversalEnvelopingAlgebra.ι ℂ x) v =
      Y.action x v
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  letI : IsSimpleModule U Y.V :=
    (TauCeti.UniversalEnvelopingAlgebra.isIrreducible_iff_isSimpleModule hι).mp hY
  exact exists_finiteSimple_centralCharacter

end ClassicalFPP.Representations
