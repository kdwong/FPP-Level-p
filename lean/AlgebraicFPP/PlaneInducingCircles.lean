import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCompactStrings
import ClassicalFPP.RationalTangent

/-! Half of the paired spin rotation gives the integral weights of the inducing circles. -/
noncomputable section
open Module ClassicalFPP.SpinClifford
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 690000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open Representation TauCeti.Comodule CompactPlane
variable {r : ℕ} {l : Fin r → ℕ}
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {M V X R : Type}
  [AddCommGroup M] [Module ℂ M] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup R] [Module ℂ R]
  {A G : Type} [Fintype A] [Group G]
  {F : CliffordAlgebra (form A) →ₐ[ℂ] End ℂ X}
  {e : PairedAxes r A} {θ : ℂ} {δ : Representation ℂ G R}
  {u : V} {b : V →ₗ[ℂ] X →ₗ[ℂ] M} {H : Fin r → End ℂ V}
  {c : TauCeti.Comodule ℂ B M}



open Langlands.RealCoveringGroups RationalComodule
variable {g : Type} [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates B g} [P.Presentation] (Z : Representations.{0} P)
    (D : PlaneFibre l u F e θ δ b H c Z.coaction)
    (rot : Fin r → AlgebraicGroupLieAlgebra ℂ B)

theorem PlaneFibre.inducing_strings (h : ∀ i, D.rotation i = tangentFunctional B (rot i)) :
    Strings l (fun i ↦ Z.action (P.inclusion ((1/2 : ℂ) • rot i))) := by
  have he (i : Fin r) : Z.action (P.inclusion ((1/2 : ℂ) • rot i)) =
      (1/2 : ℂ) • rowAction Z.coaction (D.rotation i) := by
    rw [map_smul,map_smul,h,Z.differential]
    rfl
  rw [funext he]
  exact D.strings

#print axioms PlaneFibre.inducing_strings
end ClassicalFPP.SectionSeven
