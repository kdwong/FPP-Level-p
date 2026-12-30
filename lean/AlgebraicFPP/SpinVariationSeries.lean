import AlgebraicFPP.SpinChamberInduction
import AlgebraicFPP.SpinCompactSeries

/-! The deformation argument for ordinary series in the signed chambers. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open SectionSix Module SpinClifford Axes Langlands.HarishChandra CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra
set_option quotPrecheck false
open OrdinaryGrading
variable {A g₀ : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
  {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation]
  (K : ABPTV.CompactRealization A)
  {c d ε δ : ℕ} {x y : Fin c → ℝ} {I : Finset (Fin c)}
  {X : HC.{0} ρP.pair} {μ : CompactType A} {allowed : CompactType A → Prop}
  {S : Ray → Representations.{0} P.pairCoordinates}

open Langlands.LinearAlgebraicGroups
open SignedOrder
variable (U : SpinPlanes (c+d) c → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))


local notation "ω" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)


variable {E : Type} [AddCommGroup E] [Module ℂ E]
    (V : Grade c → OrdinaryVariation P E)
local notation "M" => (fun (t : Ray) (a : Grade c) ↦ (V a).member t)
local notation "ev" => (fun (t : Ray) (a : Grade c) ↦ (V a).evaluate t)
local notation "R" => OrdinaryVariation.identifications V

/-- Compact finiteness and preservation of evaluation follow from compact
reciprocity in each chamber. -/
theorem SpinPositiveSeries.of_variations
    (B : AlgebraicKnappSteinFamily M)
    (reg : ∀ t a b, Forward (SignedOrder.line x I t) a b → B.regular t a b)
    (hcross : B.CompactInvariantOfCrossedParameters (fun a ↦ ω a.val)
      (fun t ↦ ω (SignedOrder.line x I t)) ev)
    (π : ∀ t a, M t a ⟶ M t a)
    (hp : ∀ a : Grade c, a.val = y → ∀ t v,
      Representations.linearMap (π origin a) ((R).j t a v) =
        (R).j t a (Representations.linearMap (π t a) v))
    (himg : SelectedSpinImage (P := P) x y I μ S B reg π)
    (hwall : ∀ τ, allowed τ →
      OnWalls U τ (((R).coordinates (κ := K.complexPoints) (δ := typeAt K.complexPoints τ)
        (fun a ↦ finite_at_compact_points K (M origin a) ((V a).finite origin) τ)).operators
          (e := SignedOrder.line x I) B reg)) :
    SpinPositiveSeries (P := P) K U x y I μ allowed S :=
  SpinPositiveSeries.of_compact_identifications K U
    (R) (fun a ↦ (V a).finite origin) B reg hcross π hp himg hwall

end ClassicalFPP.SectionSeven
