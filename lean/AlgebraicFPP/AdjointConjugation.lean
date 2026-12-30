import AlgebraicFPP.AdjointEvaluation

/-! Conjugating a matrix coefficient of the adjoint representation. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open WithConv RationalComodule TauCeti.Comodule Langlands.LinearAlgebraicGroups
open scoped ComplexConjugate
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation]
  (B : g →ₗ[ℂ] g →ₗ[ℂ] ℂ) (Z : g)
variable (γ : PairConjugation P)

/-- Conjugate the values and both arguments, obtaining a complex bilinear form. -/
def conjugateBilinear : g →ₗ[ℂ] g →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun X Y ↦ conj (B (γ.lie X) (γ.lie Y)))
    (by intros; rw [map_add,map_add,LinearMap.add_apply,map_add])
    (by intros; rw [map_smulₛₗ,map_smul,LinearMap.smul_apply,smul_eq_mul,
      map_mul,Complex.conj_conj,smul_eq_mul])
    (by intros; rw [map_add,map_add,map_add])
    (by intros; rw [map_smulₛₗ,map_smul,smul_eq_mul,map_mul,Complex.conj_conj,smul_eq_mul])

theorem conjugateBilinear_apply (X Y : g) :
    conjugateBilinear B γ X Y = conj (B (γ.lie X) (γ.lie Y)) := rfl

variable (hB : ∀ D X Y : g, B ⁅D,X⁆ Y = -B X ⁅D,Y⁆)

include hB in
theorem conjugateBilinear_invariant (D X Y : g) :
    conjugateBilinear B γ ⁅D,X⁆ Y = -conjugateBilinear B γ X ⁅D,Y⁆ := by
  rw [conjugateBilinear_apply,conjugateBilinear_apply,γ.bracket,γ.bracket,hB,map_neg]

theorem adjointEvaluation_conj (X : g) :
    adjointEvaluation (conjugateBilinear B γ) (γ.lie Z) P X =
      γ.coordinate.equiv (adjointEvaluation B Z P (γ.lie X)) := by
  apply R.separates
  intro p
  let k := toConv p
  change k.ofConv _ = k.ofConv _
  rw [adjointEvaluation_apply,conjugateBilinear_apply,γ.adjoint,γ.involutive,
    ← adjointEvaluation_apply B Z P,γ.coordinate.point_apply,Complex.conj_conj]

end ClassicalFPP.ABPTV
