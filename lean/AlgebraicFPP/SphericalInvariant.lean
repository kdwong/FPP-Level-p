import AlgebraicFPP.SphericalEvaluation
import AlgebraicFPP.Symplectic.ComplexMixedTrace
import AlgebraicFPP.Symplectic.TraceCoordinates
import SharedGK.Modules.Structure

/-! The Lie invariance of the compact pairing for the opposite exponents. -/

noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV SectionNine

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} [R : P.Presentation]
  {n : ℕ} {ν : Fin (n+1) → ℝ} {d : ℝ} {τ : CompactType A}

namespace SectionNine
open Descent

local notation "I" => Fin (n+1)
local notation "S" => Equiv.Perm I

namespace SphericalInduction
open RationalComodule SectionTen WithConv
variable (D : SphericalInduction R τ ν d)
local notation "B₀" => ℂ ⊗[ℝ] A
local notation "σ₀" => Equiv.refl (Fin (n+1))

namespace CompactPicture
variable {D : SphericalInduction R τ ν d} (E : D.CompactPicture)
local notation "Y" => (D.principal Fin.revPerm)
local notation "X" => (D.principal σ₀)

attribute [local instance 100] LieRing.ofAssociativeRing
open CompactMultiplicity WithConv
open scoped ComplexConjugate
variable (Γ : PairConjugation P)
  (y : Module.Dual ℂ (ℂ ⊗[ℝ] A))
  {K : Type} (p : K → Points (ℂ ⊗[ℝ] A))
  (hsep : SeparatingPointFamily fun k ↦ (p k).ofConv)
  (hp : ∀ k, Γ.coordinate.point (p k) = p k)
  (hleft : CompactHecke.IsLeftIntegral (toConv y))
  [FiniteDimensional ℂ l] (q : LieSubalgebra ℂ l) (t : TraceCoordinates P q)

include hsep hp hleft t in
/-- Opposite exponents cancel in the product on the inducing line.
The sum of the two normalizing shifts gives the parabolic adjoint trace. -/
theorem integralPairing_lie
    (χ : q → ℂ)
    (h₁ : ∀ (U : q) v,
      E.evaluation Fin.revPerm ((Y).lieAction (Γ.lie U.val) v) =
        conj (χ U) * E.evaluation Fin.revPerm v)
    (h₂ : ∀ (U : q) w, E.evaluation σ₀ ((X).lieAction U.val w) =
      (LinearMap.trace ℂ q (LieAlgebra.ad ℂ q U) - χ U) * E.evaluation σ₀ w)
    (Z : l) (v : (Y).V) (w : (X).V) :
    E.integralPairing Γ.coordinate y ((Y).lieAction Z v) w =
      E.integralPairing Γ.coordinate y v (-(X).lieAction (Γ.lie Z) w) := by
  let a := q.incl.toLinearMap.comp t.projection
  let tr := (LinearMap.trace ℂ q).comp ((LieAlgebra.ad ℂ q).toLinearMap.comp t.projection)
  have hpar (U : q) (u : (Y).V) (z : (X).V) :
      lineForm (E.evaluation Fin.revPerm ((Y).lieAction (Γ.lie U.val) u)) (E.evaluation σ₀ z) +
        lineForm (E.evaluation Fin.revPerm u) (E.evaluation σ₀ ((X).lieAction U.val z)) =
      LinearMap.trace ℂ q (LieAlgebra.ad ℂ q U) *
        lineForm (E.evaluation Fin.revPerm u) (E.evaluation σ₀ z) := by
    have hl (r s : ℂ) : lineForm r s = conj r * s := rfl
    rw [h₁,h₂,hl,hl,hl,map_mul,Complex.conj_conj]
    ring
  have h := GKCoordinates.algebraicMixedEvaluationForm_complex_invariant
    (P := P) Y X Γ R.separates (E.evaluation Fin.revPerm) (E.evaluation σ₀) lineForm y
    p hsep hp hleft t.tangent (fun i z ↦ R.adjoint_differential (t.tangent i) z)
    a t.coefficient tr t.decompose t.trace (Γ.lie Z) (fun z ↦ hpar (t.projection z)) v w
  rw [Γ.involutive] at h
  rw [pairing_eq,map_neg]
  exact eq_neg_of_add_eq_zero_left h

end CompactPicture
end SphericalInduction
end SectionNine
end ClassicalFPP
