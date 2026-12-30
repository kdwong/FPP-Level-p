import ClassicalFPP.ComplexRankOneOrbit
import AlgebraicFPP.SphericalAdjoint
import ClassicalFPP.SphericalMomentsCompact

/-! Polar functions of the two dual rows on a compact subgroup. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 970000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ComplexRankOne
open RationalComodule ABPTV WithConv TauCeti.Comodule Langlands.LinearAlgebraicGroups
open SectionNine.CompactInduction SphericalMoments
variable {g ι : Type} [LieRing g] [LieAlgebra ℂ g] (L : ComplexRankOne g ι)
local notation "E" => L.e
local notation "F" => L.f
local notation "H" => L.coroot
local notation "A" => L.axis
local notation "B" => L.form
local notation "P" i:arg => L.down i
local notation "Q" i:arg => L.up i
variable {A₀ B₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] [CommRing B₀] [HopfAlgebra ℂ B₀]
  {P₀ : GKCoordinates (ℂ ⊗[ℝ] A₀) g} {R : P₀.Presentation}
  (hB : AlgebraicPointsSeparate B₀) (u : (ℂ ⊗[ℝ] A₀) →ₐc[ℂ] B₀)
  (κ : (B₀ →ₐ[ℂ] ℂ) → R.K) (hκ : ∀ (p : B₀ →ₐ[ℂ] ℂ) f, p (u f) = R.point (κ p) f)

local notation "σ" p:arg => R.pair.adjoint (κ p)
local notation "δ" => compactLeftDifferential
local notation "λ₀" D:arg => P₀.inclusion (coordinateTangentMap u D)

/-- One minus a restricted adjoint coefficient. -/
def pole (P₀ : GKCoordinates (ℂ ⊗[ℝ] A₀) g) (V W : g) : B₀ :=
  1 - adjointCoefficient u P₀ V (B W)

include hκ in
theorem pole_point (V W : g) (p : B₀ →ₐ[ℂ] ℂ) :
    p (L.pole u P₀ V W) = 1 - B W ((σ p) V) := by
  rw [pole,map_sub,map_one,adjointCoefficient_point u κ hκ]

include hB hκ in
theorem pole_derivative (D : AlgebraicGroupLieAlgebra ℂ B₀) (V W : g) (p : B₀ →ₐ[ℂ] ℂ) :
    p (δ D (L.pole u P₀ V W)) = B ⁅λ₀ D,W⁆ ((σ p) V) := by
  have he : δ D (1 : B₀) = 0 := (SphericalMoments.rotation hB D).map_one_eq_zero
  rw [pole,map_sub,he,zero_sub,map_neg,adjointCoefficient_rotation u κ hκ,L.invariant,
    ← lie_skew W (λ₀ D),map_neg,LinearMap.neg_apply,neg_neg]


variable (d : Directions ι → AlgebraicGroupLieAlgebra ℂ B₀)
  (hd : ∀ j, P₀.inclusion (coordinateTangentMap u (d j)) = L.rotation j)
local notation "z" => L.pole u P₀ E F
local notation "w" => L.pole u P₀ F E
local notation "d₀" => d none
local notation "d₁" i:arg => d (some (Sum.inl i))
local notation "d₂" i:arg => d (some (Sum.inr i))

include hB hκ hd in
theorem circle_first : δ (d₀) (z) = (z) - 1 := by
  apply hB
  intro p
  rw [L.pole_derivative hB u κ hκ,hd,rotation,L.circle_f,map_neg,LinearMap.neg_apply,
    map_sub,L.pole_point u κ hκ,map_one]
  ring

include hB hκ hd in
theorem circle_second : δ (d₀) (w) = 1 - (w) := by
  apply hB
  intro p
  rw [L.pole_derivative hB u κ hκ,hd,rotation,L.circle_e,map_sub,L.pole_point u κ hκ,map_one]
  ring

include hB hκ hd in
theorem upper_pole (i : ι) : δ (d₂ i) (w) = 0 := by
  apply hB
  intro p
  rw [L.pole_derivative hB u κ hκ,hd,rotation,up,L.vanish_e,map_zero,LinearMap.zero_apply,
    map_zero]

include hB hκ hd in
theorem lower_pole (i : ι) : δ (d₁ i) (z) = 0 := by
  apply hB
  intro p
  rw [L.pole_derivative hB u κ hκ,hd,rotation,down,L.vanish_f,map_zero,LinearMap.zero_apply,
    map_zero]

end ClassicalFPP.ComplexRankOne
