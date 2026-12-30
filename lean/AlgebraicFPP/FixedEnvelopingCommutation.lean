import SharedGK.Modules.Basic
import SharedGK.Modules.Structure
import ClassicalFPP.RationalTangent

/-! An enveloping element invariant under the compact action commutes with its differential. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open UniversalEnvelopingAlgebra RationalComodule
open scoped TensorProduct
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation]
local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "Z" => Subalgebra.center ℂ (U)
local notation "i₀" => UniversalEnvelopingAlgebra.ι ℂ
local notation "L₀" => UniversalEnvelopingAlgebra.lift ℂ
local notation "cU" => EnvelopingCoaction.comodule P.adjoint R.preservesBracket

theorem fixed_enveloping_commutes (a : U)
    (ha : (cU).coact a = a ⊗ₜ[ℂ] (1 : A)) (D : AlgebraicGroupLieAlgebra ℂ A) :
    Commute (i₀ (P.inclusion D)) a := by
  have h := EnvelopingCoaction.differential_adjoint P.adjoint R.preservesBracket
    D (P.inclusion D) (R.adjoint_differential D) a
  change LinearMap.tensorComponent (tangentFunctional A D) ((cU).coact a) = _ at h
  have he : tangentFunctional A D 1 = 0 := by
    change Coalgebra.counit (R := ℂ) (D.val 1) = 0
    rw [D.val.map_one_eq_zero,map_zero]
  rw [ha,LinearMap.tensorComponent_tmul,he,zero_smul] at h
  exact sub_eq_zero.mp h.symm

end ClassicalFPP.ABPTV
