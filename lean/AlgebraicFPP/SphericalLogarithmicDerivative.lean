import AlgebraicFPP.SphericalPolarDifferentials
import ClassicalFPP.SphericalMomentsOrbit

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


/-- The logarithmic derivative is regular, including at the pole. -/
def polarLog (P : GKCoordinates (ℂ ⊗[ℝ] A) l)
    (W : l →ₗ[ℂ] Big) (Z : l) (a : ℂ) : B :=
  2 * (algebraMap ℂ B a - adjointCoefficient u P Z (second.comp W))

include hκ in
theorem polarLog_point (W : l →ₗ[ℂ] Big) (Z : l) (a : ℂ) (p : B →ₐ[ℂ] ℂ) :
    p (polarLog u P W Z a) = 2 * (a -
      Matrix.trace (W (R.pair.adjoint (κ p) Z)).toBlocks₂₂ / (Fintype.card T : ℂ)) := by
  rw [polarLog,map_mul,map_ofNat,map_sub,AlgHom.commutes,adjointCoefficient_point u κ hκ] <;> rfl

include hB hκ in
/-- The infinitesimal identity for the logarithmic derivative follows from
the transported grading and its trace pairing with a parabolic element. -/
theorem polarLog_identity (W : l →ₗ[ℂ] Big) (H Z : l) (a : ℂ) (E : ι → Mat)
    (D : ι → AlgebraicGroupLieAlgebra ℂ B)
    (ha : ∀ j, compactLeftDifferential (D j) (polarFunction u P W H) =
      -transverseFunction u P W H (E j))
    (horbit : ∀ p, let X := W (R.pair.adjoint (κ p) H)
                   let Y := W (R.pair.adjoint (κ p) Z)
                   (∑ i, transverse (E i) X • E i = X.toBlocks₁₂) ∧
                   X.toBlocks₁₁ = height X • (1 : Mat) ∧
                   X.toBlocks₂₂ = -height X • (1 : Mat) ∧ X * X = 1 ∧
                   X * (X*Y-Y*X) - (X*Y-Y*X) * X = (X*Y-Y*X) + (X*Y-Y*X) ∧
                   Matrix.trace (Y*X) + Matrix.trace Y = 2 * (Fintype.card T : ℂ) * a) :
    (∑ j, lowerFunction u P W Z (E j) *
        compactLeftDifferential (D j) (polarFunction u P W H)) =
      polarFunction u P W H * polarLog u P W Z a := by
  apply hB
  intro p
  obtain ⟨hb,h₁,h₂,hx,hy,ht⟩ := horbit p
  simp only [map_sum,map_mul,ha,map_neg,lowerFunction_point u κ hκ,
    transverseFunction_point u κ hκ,polarFunction_point u κ hκ,polarLog_point u κ hκ]
  exact orbit_log_derivative E _ _ a hb h₁ h₂ hx hy ht

end CompactInduction
end SectionNine
end ClassicalFPP
