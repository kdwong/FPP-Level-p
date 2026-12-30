import AlgebraicFPP.ComplexEndPole
import ClassicalFPP.ComplexMomentsHorizontal

/-! The polar derivatives on the two root rows. -/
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

include hB hκ hd in
theorem transverse_plus (i : ι) (p : B₀ →ₐ[ℂ] ℂ) :
    p (δ (d₂ i) (z)) = -B (L.fp i) ((σ p) E) := by
  rw [L.pole_derivative hB u κ hκ,hd,rotation,L.up_f,map_neg,LinearMap.neg_apply]

include hB hκ hd in
theorem transverse_minus (i : ι) :
    δ (d₁ i) (w) = adjointCoefficient u P₀ F (B (L.ep i)) := by
  apply hB
  intro p
  rw [L.pole_derivative hB u κ hκ,hd,rotation,L.down_e,adjointCoefficient_point u κ hκ]

include hB hκ hd in
theorem transverse_second (i : ι) :
    δ (d₂ i) (δ (d₁ i) (w)) = (w) - 1 := by
  rw [L.transverse_minus hB u κ hκ d hd]
  apply hB
  intro p
  rw [adjointCoefficient_rotation u κ hκ,hd,rotation,L.invariant,
    ← lie_skew (L.ep i) (Q i),L.up_ep,map_neg,LinearMap.neg_apply,map_sub,
    L.pole_point u κ hκ,map_one]
  ring

variable [Fintype ι] (hσ : ∀ p, L.Orbit (R.pair.adjoint (κ p)))

include hB hκ hd hσ in
theorem pole_coordinates :
    ComplexMoments.Coordinates (z) (w) (SphericalMoments.rotation hB (d₀))
      (fun i ↦ SphericalMoments.rotation hB (d₂ i))
      (fun i ↦ SphericalMoments.rotation hB (d₁ i)) (Fintype.card ι:ℝ) := by
  refine ⟨L.circle_first hB u κ hκ d hd,L.circle_second hB u κ hκ d hd,
    L.upper_pole hB u κ hκ d hd,L.lower_pole hB u κ hκ d hd,?_,?_⟩
  · change (∑ i, δ (d₂ i) (z) * δ (d₁ i) (w)) = (z)*(w) - (z) - (w)
    apply hB
    intro p
    simp only [map_sum,map_mul,map_sub,L.transverse_plus hB u κ hκ d hd,
      L.transverse_minus hB u κ hκ d hd,adjointCoefficient_point u κ hκ,
      L.pole_point u κ hκ]
    exact (hσ p).mixed
  change (∑ i, δ (d₂ i) (δ (d₁ i) (w))) = ((Fintype.card ι:ℝ):ℂ) • ((w)-1)
  simp only [L.transverse_second hB u κ hκ d hd,Finset.sum_const,Finset.card_univ,
    Complex.ofReal_natCast,Nat.cast_smul_eq_nsmul]

end ClassicalFPP.ComplexRankOne
