import AlgebraicFPP.ComplexEndCoordinates
import ClassicalFPP.ComplexRankOneExponents

/-! The compact vector field differentiating the two polar factors. -/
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


variable (d : Directions ι → AlgebraicGroupLieAlgebra ℂ B₀)
  (hd : ∀ j, P₀.inclusion (coordinateTangentMap u (d j)) = L.rotation j)
local notation "z" => L.pole u P₀ E F
local notation "w" => L.pole u P₀ F E
local notation "d₀" => d none
local notation "d₁" i:arg => d (some (Sum.inl i))
local notation "d₂" i:arg => d (some (Sum.inr i))
variable [Fintype ι] (hσ : ∀ p, L.Orbit (R.pair.adjoint (κ p)))

local notation "β" Z:arg j:arg => adjointCoefficient u P₀ Z (L.coefficient j)
local notation "r₁" Z:arg => (adjointCoefficient u P₀ Z (B F) + B E Z • (1:B₀))
local notation "r₂" Z:arg => (adjointCoefficient u P₀ Z (B E) + B F Z • (1:B₀))

include hB hκ hd in
theorem field_pole (Z V W : g) (p : B₀ →ₐ[ℂ] ℂ) :
    p (∑ j, β Z j * δ (d j) (L.pole u P₀ V W)) =
      B ⁅L.correction ((σ p) Z),W⁆ ((σ p) V) := by
  simp only [map_sum,map_mul,adjointCoefficient_point u κ hκ,L.pole_derivative hB u κ hκ,hd]
  exact L.derivative_sum _ _ _

include hB hκ hd hσ in
theorem polar_fields {S Z : g} (hs : L.Commutes (S-A))
    (hz : Z ∈ nonnegativeAdjointSubalgebra S) :
    (∑ j, β Z j * δ (d j) (z)) = (z) * r₁ Z ∧
      (∑ j, β Z j * δ (d j) (w)) = (w) * r₂ Z := by
  constructor
  · apply hB
    intro p
    rw [L.field_pole hB u κ hκ d hd,map_mul,L.pole_point u κ hκ,map_add,
      adjointCoefficient_point u κ hκ,map_smul,map_one,smul_eq_mul,mul_one]
    exact (hσ p).first hs hz
  apply hB
  intro p
  rw [L.field_pole hB u κ hκ d hd,map_mul,L.pole_point u κ hκ,map_add,
    adjointCoefficient_point u κ hκ,map_smul,map_one,smul_eq_mul,mul_one]
  exact (hσ p).second hs hz

include hκ hd in
theorem field_divergence (Z : g) (p : B₀ →ₐ[ℂ] ℂ) :
    p (∑ j, δ (d j) (β Z j)) = ∑ j, L.coefficient j ⁅L.rotation j,(σ p) Z⁆ := by
  simp only [map_sum,adjointCoefficient_rotation u κ hκ,hd]

include hκ hd in
theorem field_character {S Z : g} (hs : L.Commutes (S-A))
    (hz : Z ∈ nonnegativeAdjointSubalgebra S) (p : B₀ →ₐ[ℂ] ℂ) (η : Module.Dual ℂ g)
    (hη : η ((σ p) Z) = η Z) (t x : ℝ) :
    L.exponent η t x ((σ p) Z - L.correction ((σ p) Z)) +
      ∑ j, p (β Z j) * η (L.rotation j) =
    p (L.exponent η t (-x) Z • (1:B₀) + (∑ j, δ (d j) (β Z j)) +
      (plus ι t x:ℂ) • r₁ Z + (minus ι t x:ℂ) • r₂ Z) := by
  rw [map_add,map_add,map_add,L.field_divergence u κ hκ d hd]
  simp only [map_smul,map_add,map_one,smul_eq_mul,mul_one,adjointCoefficient_point u κ hκ]
  exact L.reflection_identity hs hz _ η hη t x

end ClassicalFPP.ComplexRankOne
