import AlgebraicFPP.SphericalRestrictedAction
import SharedGK.Modules.Structure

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
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} {R : P.Presentation}
  {n : ℕ} {ν : Fin (n+1) → ℝ} {d : ℝ} {τ : CompactType A}

namespace SectionNine
open Descent

local notation "I" => Fin (n+1)
local notation "S" => Equiv.Perm I

namespace CompactInduction
open RationalComodule WithConv
variable {M : Subgroup R.K} {X : GK.{0} R.pair} (F : CompactInduction R M X)
local notation "B₀" => ℂ ⊗[ℝ] A

open TauCeti.Comodule Langlands.LinearAlgebraicGroups

open SphericalMoments
variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (hB : AlgebraicPointsSeparate B) (u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B)
  (κ : (B →ₐ[ℂ] ℂ) → R.K) (hκ : ∀ (p : B →ₐ[ℂ] ℂ) f, p (u f) = R.point (κ p) f)
local notation "Pts" => WithConv (B →ₐ[ℂ] ℂ)

/-- The restriction to a compact subgroup of a coefficient of the adjoint action. -/
def adjointCoefficient (P : GKCoordinates (ℂ ⊗[ℝ] A) l) (Z : l) (f : Module.Dual ℂ l) : B :=
  letI := P.adjoint
  u (matrixCoefficient (C := ℂ ⊗[ℝ] A) f Z)

include hκ in
theorem adjointCoefficient_point (Z : l) (f : Module.Dual ℂ l) (p : B →ₐ[ℂ] ℂ) :
    p (adjointCoefficient u P Z f) = f (R.pair.adjoint (κ p) Z) := by
  letI := P.adjoint
  rw [adjointCoefficient,hκ]
  have he := matrixCoefficient_atPoint P.adjoint (R.pointsEquiv (κ p)) f Z
  rw [show (R.pointsEquiv (κ p)).ofConv = R.point (κ p) from rfl] at he
  rw [he,R.adjoint]

include hκ in
/-- Left differentiation of a restricted adjoint coefficient is computed by
the Lie bracket, with the tangent vector in the first argument. -/
theorem adjointCoefficient_rotation (D : AlgebraicGroupLieAlgebra ℂ B)
    (Z : l) (f : Module.Dual ℂ l) (p : B →ₐ[ℂ] ℂ) :
    p (compactLeftDifferential D (adjointCoefficient u P Z f)) =
      f ⁅P.inclusion (coordinateTangentMap u D), R.pair.adjoint (κ p) Z⁆ := by
  letI := P.adjoint
  rw [adjointCoefficient,← pullback_derivative,compactLeftDifferential_matrixCoefficient P.adjoint]
  have he := adjointCoefficient_point u κ hκ Z
    (f.comp (lieAction l (coordinateTangentMap u D))) p
  refine he.trans ?_
  exact congrArg f (R.adjoint_differential (coordinateTangentMap u D) _)

end CompactInduction
end SectionNine
end ClassicalFPP
