import AlgebraicFPP.AdjointConjugation

/-! The invariant bilinear form obtained by integrating two adjoint coefficients. -/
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
variable (Λ : Module.Dual ℂ A) (hl : CompactHecke.IsLeftIntegral (toConv Λ))
local notation "u" => adjointEvaluation (conjugateBilinear B γ) (γ.lie Z) P
local notation "v" => adjointEvaluation B Z P

/-- For real arguments this is the integral of a product, conjugated
in the first factor. Both arguments are extended complex linearly. -/
def adjointIntegral (P : GKCoordinates A g) [S : P.Presentation] (γ : PairConjugation P)
    (Λ : Module.Dual ℂ A) : g →ₗ[ℂ] g →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun X Y ↦ Λ (adjointEvaluation (conjugateBilinear B γ) (γ.lie Z) P X *
      adjointEvaluation B Z P Y))
    (by intros; rw [map_add,add_mul,map_add])
    (by intros; rw [map_smul,smul_mul_assoc,map_smul])
    (by intros; rw [map_add,mul_add,map_add])
    (by intros; rw [map_smul,mul_smul_comm,map_smul])

theorem adjointIntegral_apply (X Y : g) :
    adjointIntegral B Z P γ Λ X Y = Λ ((u) X * (v) Y) := rfl

theorem adjointIntegral_real (X Y : g) (hx : γ.lie X = X) :
    adjointIntegral B Z P γ Λ X Y = Λ (γ.coordinate.equiv ((v) X) * (v) Y) := by
  rw [adjointIntegral_apply,adjointEvaluation_conj,hx]

variable (hB : ∀ D X Y : g, B ⁅D,X⁆ Y = -B X ⁅D,Y⁆)

include hB hl in
theorem adjointIntegral_invariant (D : AlgebraicGroupLieAlgebra ℂ A) (X Y : g) :
    adjointIntegral B Z P γ Λ ⁅P.inclusion D,X⁆ Y =
      -adjointIntegral B Z P γ Λ X ⁅P.inclusion D,Y⁆ := by
  have h := compactLeftDifferential_functional_zero Λ hl D ((u) X * (v) Y)
  rw [compactLeftDifferential_mul R.separates,
    adjointEvaluation_derivative _ _ (conjugateBilinear_invariant B γ hB),
    adjointEvaluation_derivative _ _ hB,neg_mul,mul_neg,map_add,map_neg,map_neg,
    ← neg_add,neg_eq_zero] at h
  exact eq_neg_of_add_eq_zero_left h

end ClassicalFPP.ABPTV
