import ClassicalFPP.SectionEightOppositeAxis

/-! The normalized exponents at opposite real parameters sum to the parabolic trace after conjugation. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open RationalComodule Langlands.HarishChandra CategoryTheory DualTraceFamilies
open SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*(r+1) + δ)
  {z : Fin n → ℝ} (T : DiagonalChamber C z) (hδ : δ ≤ 1)
  (t : ℂ) (x : Fin (r+1) → ℝ)

local notation "I" => Fin (r+1)
local notation "q" => C.splitParabolic hd
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "H" => C.splitElement hd
local notation "L" => C.defining

open scoped ComplexConjugate
variable (Γ : PairConjugation P.pairCoordinates)
  (hΓ : ∀ X, Γ.lie X = complexificationConjugation g X)
  (hr : ∀ i, complexificationConjugation g (C.splitAxis hd i) = C.splitAxis hd i)
local notation "α" => C.inducingDifferential hd T hδ t x
local notation "β" => C.inducingDifferential hd T hδ t (-x)
local notation "hq" => C.real_parabolic hd Γ hΓ hr
local notation "τ₀" => C.parabolicConjugate hd Γ hΓ hr
local notation "Δ₀" => oppositeTraceDifference (H) Γ (hq) (α) (β)
variable (hs : ∀ D, conj (C.determinantTrace t (P.inclusion (Γ.coordinate.tangent D))) +
    C.determinantTrace t (P.inclusion D) = 0)

include hs in
theorem opposite_trace (X : q) :
    conj ((β) ((τ₀) X)) + (α) X = LinearMap.trace ℂ (q) (ad ℂ (q) X) := by
  apply sub_eq_zero.mp
  change (Δ₀) X = 0
  refine zero_on_parabolic_of_zero_on_centralizer (H) (Δ₀)
    (oppositeTraceDifference_bracket (H) Γ (hq) (α) (β)) ?_ X
  intro Y hy
  obtain ⟨Z,c,hZ,rfl⟩ := C.centralizer_decomposition hd hδ Y hy
  rw [map_add,map_sum,C.opposite_compact hd T hδ t x Γ hΓ hr hs Z hZ,zero_add]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul,C.opposite_axis hd T hδ t x Γ hΓ hr i,smul_zero]

end ClassicalFPP.SectionEight.StarCoordinates
