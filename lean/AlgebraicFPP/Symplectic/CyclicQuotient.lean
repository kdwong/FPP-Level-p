import AlgebraicFPP.Symplectic.CyclicImage
import ClassicalFPP.RationalComoduleExact
import ClassicalFPP.RationalComoduleProduct
import ClassicalFPP.RationalLieAction

noncomputable section
open Module Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace ClassicalFPP.CyclicSpace

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V : Type} [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] (r : g →ₗ⁅ℂ⁆ Module.End ℂ V) (v : V)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => (UniversalEnvelopingAlgebra.ι ℂ : g →ₗ⁅ℂ⁆ U)
local notation "extend" => UniversalEnvelopingAlgebra.lift ℂ r

open RationalComodule

variable {B : Type} [CommRing B] [Bialgebra ℂ B]

/-- If the kernel of a linear map is a rational subrepresentation, its
image has the quotient action with the prescribed differential. -/
theorem quotient_action {A : Type} [AddCommGroup A] [Module ℂ A]
    (d : TauCeti.Comodule ℂ B A) (f : A →ₗ[ℂ] V)
    (T : letI := d; TauCeti.Subcomodule ℂ B A) (ht : T.carrier = LinearMap.ker f) :
    ∃ c : TauCeti.Comodule ℂ B (LinearMap.range f),
      letI := d
      letI := c
      ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (u : A),
        lieAction _ D (f.rangeRestrict u) = f.rangeRestrict (lieAction _ D u) := by
  let _ := d
  let Q := A ⧸ T.carrier
  let _ : TauCeti.Comodule ℂ B Q := quotient T
  let e : Q ≃ₗ[ℂ] LinearMap.range f :=
    (Submodule.quotEquivOfEq _ _ ht).trans (LinearMap.quotKerEquivRange f)
  let c := transport (quotient T) e.symm
  let _ := c
  refine ⟨c, ?_⟩
  intro D u
  let π := quotientMap T
  let j := transportHom (quotient T) e.symm
  have he (w : A) : j (f.rangeRestrict w) = π w := by
    change e.symm (f.rangeRestrict w) = _
    apply e.symm_apply_eq.mpr
    exact Subtype.ext (LinearMap.quotKerEquivRange_apply_mk f w).symm
  apply e.symm.injective
  change j (coactComponent (tangentFunctional B D) (f.rangeRestrict u)) =
    j (f.rangeRestrict _)
  rw [← differential_natural D j, he, he, differential_natural D π]
  rfl

end ClassicalFPP.CyclicSpace
