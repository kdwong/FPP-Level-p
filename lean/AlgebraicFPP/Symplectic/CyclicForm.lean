import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.CyclicGK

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

open Oscillator RationalComodule

variable {σ : Type} [Fintype σ]
variable (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ (MvPolynomial σ ℂ))
local notation "W" => LinearMap.range (orbit ρ 1)

/-- The restriction of the positive polynomial form to the cyclic space. -/
def restrictedForm : (W) →ₗ⋆[ℂ] (W) →ₗ[ℂ] ℂ where
  toFun := fun v ↦ (form v.val).comp (W).subtype
  map_add' v w := by
    apply LinearMap.ext
    intro p
    simp only [Submodule.coe_add, LinearMap.comp_apply, map_add, LinearMap.add_apply]
  map_smul' z v := by
    apply LinearMap.ext
    intro p
    simp only [Submodule.coe_smul_of_tower, LinearMap.comp_apply, map_smulₛₗ,
      LinearMap.smul_apply]

theorem restrictedForm_symm : (restrictedForm ρ).IsSymm :=
  ⟨fun p q ↦ symmetry.eq p.val q.val⟩

theorem restrictedForm_pos (p : W) (hp : p ≠ 0) : 0 < (restrictedForm ρ p p).re :=
  form_pos p.val (fun e ↦ hp (Subtype.ext e))

theorem restrictedForm_skew (x : g) (h : ∀ p q, form (ρ x p) q = -form p (ρ x q))
    (p q : W) : restrictedForm ρ (action ρ 1 x p) q +
      restrictedForm ρ p (action ρ 1 x q) = 0 := by
  change form (ρ x p.val) q.val + form p.val (ρ x q.val) = 0
  rw [h, neg_add_cancel]

variable {B : Type} [CommRing B] [Bialgebra ℂ B] (Q : GKCoordinates B g)

/-- Admissibility follows from the infinitesimal action of the scalar
compact matrices. -/
theorem finite_of_degree (c : TauCeti.Comodule ℂ B (W)) (h : Q.Equations c (action ρ 1))
    (D : AlgebraicGroupLieAlgebra ℂ B) (b : ℂ)
    (hz : ∀ p, ρ (Q.inclusion D) p = euler σ p + b • p) : FiniteTypeMultiplicities c := by
  let _ := c
  refine finite_multiplicities c (W).subtype (W).subtype_injective D b ?_
  intro p
  have hd : lieAction (W) D = action ρ 1 (Q.inclusion D) := (h.1 D).symm
  rw [hd]
  exact hz p.val

end ClassicalFPP.CyclicSpace
