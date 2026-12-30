import AlgebraicFPP.SphericalOrbitCoordinates
import ClassicalFPP.SphericalMomentsDualCoordinates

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


include hB hκ in
/-- A tangent rotation differentiates the polar coordinate to the negative
of the corresponding transverse coordinate. -/
theorem polarFunction_rotation (W : l →ₗ[ℂ] Big) (H : l) (E G : Mat)
    (D : AlgebraicGroupLieAlgebra ℂ B)
    (hd : ∀ Y, W ⁅P.inclusion (coordinateTangentMap u D), Y⁆ =
      generator E G * W Y - W Y * generator E G)
    (ht : ∀ p, let X := W (R.pair.adjoint (κ p) H)
               Matrix.trace (X.toBlocks₁₂ * G) = Matrix.trace (E * X.toBlocks₂₁)) :
    compactLeftDifferential D (polarFunction u P W H) = -transverseFunction u P W H E := by
  have he : compactLeftDifferential D (1 : B) = 0 :=
    (rotation hB D).map_one_eq_zero
  apply hB
  intro p
  rw [polarFunction,map_sub,he,zero_sub,map_neg,map_neg,adjointCoefficient_rotation u κ hκ,
    transverseFunction_point u κ hκ]
  change -height (W ⁅P.inclusion (coordinateTangentMap u D), R.pair.adjoint (κ p) H⁆) = _
  rw [hd,height_bracket _ _ _ (ht p)]

include hB hκ in
theorem transverseFunction_rotation (W : l →ₗ[ℂ] Big) (H : l) (E G : Mat)
    (D : AlgebraicGroupLieAlgebra ℂ B)
    (hd : ∀ Y, W ⁅P.inclusion (coordinateTangentMap u D), Y⁆ =
      generator E G * W Y - W Y * generator E G)
    (h : E*G=1) (h' : G*E=1)
    (ht : ∀ p, let X := W (R.pair.adjoint (κ p) H)
               Matrix.trace X.toBlocks₂₂ = -Matrix.trace X.toBlocks₁₁) :
    compactLeftDifferential D (transverseFunction u P W H E) = polarFunction u P W H - 1 := by
  apply hB
  intro p
  rw [transverseFunction,adjointCoefficient_rotation u κ hκ,map_sub,
    polarFunction_point u κ hκ,map_one]
  change transverse E (W ⁅P.inclusion (coordinateTangentMap u D), R.pair.adjoint (κ p) H⁆) = _
  rw [hd,transverse_bracket E G h h' _ (ht p)]
  ring

include hB hκ in
theorem transverseFunction_squares (W : l →ₗ[ℂ] Big) (H : l) (E : ι → Mat)
    (hb : ∀ p, let X := W (R.pair.adjoint (κ p) H)
               ∑ i, transverse (E i) X • E i = X.toBlocks₁₂)
    (hh : ∀ p, let X := W (R.pair.adjoint (κ p) H)
               X.toBlocks₁₁ = height X • (1 : Mat))
    (hx : ∀ p, let X := W (R.pair.adjoint (κ p) H)
               X * X = 1) :
    ∑ i, transverseFunction u P W H (E i) * transverseFunction u P W H (E i) =
        polarFunction u P W H * (2-polarFunction u P W H) := by
  apply hB
  intro p
  rw [map_sum,map_mul,map_sub,map_ofNat,polarFunction_point u κ hκ]
  simp only [map_mul,transverseFunction_point u κ hκ]
  exact transverse_norm E _ (hb p) (hh p) (hx p)

end CompactInduction
end SectionNine
end ClassicalFPP
