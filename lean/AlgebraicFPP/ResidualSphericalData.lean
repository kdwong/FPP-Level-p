import SharedGK.Modules.Basic
import AlgebraicFPP.RealSphericalFactor
import AlgebraicFPP.QuaternionicSphericalFactor
import AlgebraicFPP.ComplexSphericalFactor

noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV SectionNine

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} (R : P.Presentation)

namespace SectionNine
open Descent RationalComodule SectionTen WithConv CompactMultiplicity
open SectionFour SectionFive ActiveBlock CompactInduction
attribute [local instance 100] LieRing.ofAssociativeRing

variable (Γ : PairConjugation P) (J : HC.{0} R.pair) (τ : CompactType A)
  (F : Factor) (t : ℕ) [NeZero t]
local notation "T" => Fin t
local notation "Full" => Matrix (Fin (F.n+1) × Fin t) (Fin (F.n+1) × Fin t) ℂ

/-- The spherical residual factor at the diagonal exponents of a real
or quaternionic block. The involution on a scalar block is transpose
for a real line and adjugation for a quaternionic line. The image of
the designated compact type is the traceless self-adjoint subspace. -/
def ResidualSphericalData (ρ : Matrix (Fin t) (Fin t) ℂ → Matrix (Fin t) (Fin t) ℂ) : Prop :=
  ∃ (L : l ≃ₗ⁅ℂ⁆ (Full)) (Y : (Fin τ.dim → ℂ) →ₗ[ℂ] l),
    (∀ k w, R.pair.adjoint k (Y w) = Y (R.action τ.action k w)) ∧
    (∀ X : Full, (∃ w, L (Y w) = X) ↔
      X.trace = 0 ∧ ∀ j k, ρ (entry X j k) = entry X k j) ∧
    (∀ i j, Γ.lie (L.symm (planeRotation T i j)) = L.symm (planeRotation T i j)) ∧
    (∀ Z, Z ∈ P.inclusion.range ↔ Skew ρ (L Z)) ∧
    (∀ j, Γ.lie (L.symm (axis T j)) = L.symm (axis T j)) ∧
    (∀ k : R.K, ∃ g : (Full)ˣ, ∀ Z, matrixAdjoint R L k Z = g.val * Z * (↑g⁻¹ : Full)) ∧
    HasInfinitesimalCharacter J.obj.lieAction (sphericalCharacter L F.ν)

end SectionNine
end ClassicalFPP
