import AlgebraicFPP.ComplexEndField
import AlgebraicFPP.CharacterComplexIntegral
import AlgebraicFPP.SphericalPolarStabilizer

/-! The normalized reflection on a complex hyperbolic factor. -/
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
open CompactHecke
local notation "Pts" => WithConv (B₀ →ₐ[ℂ] ℂ)

include hκ in
theorem pole_stabilizer {M : Subgroup R.K}
    (hm : ∀ m ∈ M, R.pair.adjoint m E = E ∧ R.pair.adjoint m F = F)
    (hm' : ∀ m ∈ M, ∃ t : Pts, κ t.ofConv = m) :
    ∀ k ∈ M, ∃ t : Pts,
      (∀ p : Pts, (p*t).ofConv (z) = p.ofConv (z)) ∧
      (∀ p : Pts, (p*t).ofConv (w) = p.ofConv (w)) ∧
      ∀ p : Pts, ∃ m ∈ M, κ p.ofConv * k = m * κ (p*t).ofConv := by
  intro k hk
  obtain ⟨t,ht⟩ := hm' k hk
  refine ⟨t,?_,?_,?_⟩
  · intro p
    rw [L.pole_point u κ hκ,L.pole_point u κ hκ,subgroup_point_mul u κ hκ,ht,
      map_mul,Module.End.mul_apply,(hm k hk).1]
  · intro p
    rw [L.pole_point u κ hκ,L.pole_point u κ hκ,subgroup_point_mul u κ hκ,ht,
      map_mul,Module.End.mul_apply,(hm k hk).2]
  intro p
  exact ⟨1,M.one_mem,by rw [one_mul,subgroup_point_mul u κ hκ,ht]⟩

variable {X : HC.{0} R.pair} (c : CharacterCoefficient R X)

include hB hκ hd hσ in
/-- Reflection of the last real exponent. The differential of the
compact character need agree with the invariant summand $η$ only
on the specified compact directions. -/
theorem reflection {M : Subgroup R.K}
    (hm : ∀ m ∈ M, ∀ v, c.value (X.obj.compactAction m v) = c.character m * c.value v)
    (hm₀ : ∀ m ∈ M, R.pair.adjoint m E = E ∧ R.pair.adjoint m F = F)
    (hm' : ∀ m ∈ M, ∃ t : Pts, κ t.ofConv = m)
    (Λ : Module.Dual ℂ B₀) (h1 : Λ 1 = 1) (hΛ : IsLeftIntegral (toConv Λ))
    (hr : ∀ t : Pts, ∀ b, Λ (atPoint t.ofConv (inferInstance : TauCeti.Comodule ℂ B₀ B₀) b) = Λ b)
    (S : g) (hs : L.Commutes (S-A))
    (hq : ∀ p (Z : nonnegativeAdjointSubalgebra S),
      (σ p) Z.val - L.correction ((σ p) Z.val) ∈ nonnegativeAdjointSubalgebra S)
    (η : Module.Dual ℂ g) (hη : ∀ p Z, η ((σ p) Z) = η Z)
    (hc : ∀ j, c.weight (coordinateTangentMap u (d j)) = η (L.rotation j))
    (t x : ℝ) (ht : |t| ≤ 1/2) (hx : 0 < x)
    (he : ∀ (Z : nonnegativeAdjointSubalgebra S) v,
      c.value (X.obj.lieAction Z.val v) = L.exponent η t x Z.val * c.value v) :
    c.HasBlockFunctional M (nonnegativeAdjointSubalgebra S)
      (fun Z ↦ L.exponent η t (-x) Z.val) κ := by
  obtain ⟨h₁,h₂⟩ := regular ι ht hx
  refine c.complex_integral hB u κ hκ hm (nonnegativeAdjointSubalgebra S)
    (fun Z ↦ L.exponent η t x Z.val) _ he Λ h1 hΛ (z) (w) (d₀) (fun i ↦ d₂ i)
    (fun i ↦ d₁ i) (L.pole_coordinates hB u κ hκ d hd hσ) (by positivity) hr
    (L.pole_stabilizer u κ hκ hm₀ hm') h₁ h₂ d ?_
  intro Z
  obtain ⟨hr₁,hr₂⟩ := L.polar_fields hB u κ hκ d hd hσ hs Z.property
  refine ⟨fun j ↦ β Z.val j,r₁ Z.val,r₂ Z.val,hr₁,hr₂,fun p ↦
    ⟨⟨_,hq p Z⟩,?_,?_⟩⟩
  · simp only [adjointCoefficient_point u κ hκ,hd,← L.correction_apply,sub_add_cancel]
  simp only [hc]
  exact L.field_character u κ hκ d hd hs Z.property p η (hη p Z.val) t x

end ClassicalFPP.ComplexRankOne
