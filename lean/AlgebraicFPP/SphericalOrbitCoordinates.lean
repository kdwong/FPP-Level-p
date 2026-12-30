import AlgebraicFPP.SphericalAdjoint
import ClassicalFPP.SphericalMomentsTraceForms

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

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {ι : Type} [Fintype ι]
local notation "Mat" => Matrix T T ℂ
local notation "Big" => Matrix (T ⊕ T) (T ⊕ T) ℂ


/-- The function on the compact subgroup which vanishes at the positive pole. -/
def polarFunction (P : GKCoordinates (ℂ ⊗[ℝ] A) l)
    (W : l →ₗ[ℂ] Big) (H : l) : B :=
  1 - adjointCoefficient u P H (heightForm.comp W)

def transverseFunction (P : GKCoordinates (ℂ ⊗[ℝ] A) l)
    (W : l →ₗ[ℂ] Big) (H : l) (E : Mat) : B :=
  adjointCoefficient u P H ((transverseForm E).comp W)

def lowerFunction (P : GKCoordinates (ℂ ⊗[ℝ] A) l)
    (W : l →ₗ[ℂ] Big) (Z : l) (E : Mat) : B :=
  adjointCoefficient u P Z ((lowerForm E).comp W)

include hκ in
theorem polarFunction_point (W : l →ₗ[ℂ] Big) (H : l) (p : B →ₐ[ℂ] ℂ) :
    p (polarFunction u P W H) = 1 - height (W (R.pair.adjoint (κ p) H)) := by
  rw [polarFunction,map_sub,map_one,adjointCoefficient_point u κ hκ]
  rfl

include hκ in
theorem transverseFunction_point (W : l →ₗ[ℂ] Big) (H : l) (E : Mat) (p : B →ₐ[ℂ] ℂ) :
    p (transverseFunction u P W H E) = transverse E (W (R.pair.adjoint (κ p) H)) :=
  adjointCoefficient_point u κ hκ _ _ _

include hκ in
theorem lowerFunction_point (W : l →ₗ[ℂ] Big) (Z : l) (E : Mat) (p : B →ₐ[ℂ] ℂ) :
    p (lowerFunction u P W Z E) = lower E (W (R.pair.adjoint (κ p) Z)) :=
  adjointCoefficient_point u κ hκ _ _ _

include hκ in
theorem lowerFunction_rotation (W : l →ₗ[ℂ] Big) (Z : l) (E : Mat)
    (D : AlgebraicGroupLieAlgebra ℂ B) (p : B →ₐ[ℂ] ℂ) :
    p (compactLeftDifferential D (lowerFunction u P W Z E)) =
      lower E (W ⁅P.inclusion (coordinateTangentMap u D), R.pair.adjoint (κ p) Z⁆) :=
  adjointCoefficient_rotation u κ hκ D Z ((lowerForm E).comp W) p

end CompactInduction
end SectionNine
end ClassicalFPP
