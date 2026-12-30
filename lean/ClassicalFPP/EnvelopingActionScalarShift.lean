import SharedGK.Modules.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality
import Mathlib.Data.Complex.Basic

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

/-- If each operator of one infinitesimal action differs by a scalar
from an operator of another, the image of the first enveloping action
is contained in the image of the second. -/
theorem envelopingRange_le_of_scalarShift
    {g p V : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing p] [LieAlgebra ℂ p]
    [AddCommGroup V] [Module ℂ V]
    (d : g →ₗ⁅ℂ⁆ Module.End ℂ V) (D : p →ₗ⁅ℂ⁆ Module.End ℂ V)
    (i : g → p) (c : g → ℂ)
    (hshift : ∀ X, d X = D (i X) - algebraMap ℂ (Module.End ℂ V) (c X)) :
    (UniversalEnvelopingAlgebra.lift ℂ d).range ≤ (UniversalEnvelopingAlgebra.lift ℂ D).range := by
  let A := (UniversalEnvelopingAlgebra.lift ℂ D).range
  rintro _ ⟨u, rfl⟩
  change UniversalEnvelopingAlgebra.lift ℂ d u ∈ A
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | «ι» X =>
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, hshift]
    exact A.sub_mem ⟨UniversalEnvelopingAlgebra.ι ℂ (i X), UniversalEnvelopingAlgebra.lift_ι_apply _ _ _⟩
      (A.algebraMap_mem (c X))
  | algebraMap z =>
    rw [AlgHom.commutes]
    exact A.algebraMap_mem z
  | add a b ha hb =>
    rw [map_add]
    exact A.add_mem ha hb
  | mul a b ha hb =>
    rw [map_mul]
    exact A.mul_mem ha hb

end ClassicalFPP
