import ClassicalFPP.SectionEightGrading
import AlgebraicFPP.HCBottomLayer

/-! The actual bottom-layer input for the grading of the longest interval. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix ClassicalFPP.SectionSeven
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2400
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P} {n : ℕ}

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "J" => Fin n ⊕ Fin n

theorem minimal_of_normal {W : Type*} [AddCommGroup W] [Module ℝ W]
    (B : LinearMap.BilinForm ℝ W) (hs : B.IsSymm) (hp : ∀ v, v ≠ 0 → 0 < B v v) (v p q : W)
    (hn : 0 ≤ B (p - q) (v - p)) : B (v - p) (v - p) ≤ B (v - q) (v - q) := by
  rcases eq_or_ne p q with rfl|h
  · exact le_rfl
  have hpos := hp (p - q) (sub_ne_zero.mpr h)
  rw [show v - q = (v - p) + (p - q) by abel]
  simp only [map_add,LinearMap.add_apply,hs.eq (v-p) (p-q)]
  linarith

namespace StarCoordinates
variable (C : StarCoordinates D n)
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] (T : BottomLayerCartan D Q)
local notation "opp" => opposite (n := n)
local notation "color" => side (n := n)

variable [Nontrivial (Fin n)] {m : Fin n → ℤ} {hm : Antitone m}
  {hp : ∀ i j, m i % 2 = m j % 2} {d : ℕ} {t : ℤ}
local notation "S" => Sites.ofWeight m hm hp

theorem signed_isLambdaA (hm : Antitone m) (hp : ∀ i j, m i % 2 = m j % 2)
    (hz : T.Dominant (fun _ ↦ True) (C.weight m + 2 • D.rho)) :
    T.IsLambdaA (C.weight m)
      (realCoordinateWeightMap C.basis (Sites.ofWeight m hm hp).signedContent) := by
  refine ⟨hz,?_⟩
  rw [C.shifted_weight hm hp] at hz ⊢
  let A := Sites.ofWeight m hm hp
  have ho := Sites.ofWeight_strictAnti hm hp
  let p := realCoordinateWeightMap C.basis A.signedContent
  refine ⟨C.signed_dominant T ho hz,?_⟩
  intro q hq
  apply minimal_of_normal D.weightForm D.symmetric D.positive _ p q
  exact C.signed_normal T ho hz hq

variable {X : Langlands.HarishChandra.HC.{0} ρP.pair} {μ : CompactType A₀}

/-- The bottom-layer datum constructed from the lowest weight, the chamber
containing its compact shift, and the grading. -/
def intervalInput (L : Longest (S) d t)
    (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρP X).IsIrreducible) (hlow : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρP X).coaction μ)
    (hμ : D.IsHighestWeight μ (C.weight m))
    (hz : T.Dominant (fun _ ↦ True) (C.weight m + 2 • D.rho))
    (hg : ∀ i, (C.coords T.compactGrading i).re =
      if i ∈ Set.range L.index then 0 else (S).signedContent i) :
    ABPTV.BottomLayerInput T X where
  lowestType := μ
  weight := C.weight m
  lambdaA := realCoordinateWeightMap C.basis (S).signedContent
  irreducible := hX
  lowest := hlow
  highest := hμ
  dominant := C.compact_dominant T hm
  projection := C.signed_isLambdaA T hm hp hz
  contains := C.longest_contains T hm hp (C.signed_isLambdaA T hm hp hz) L hg

end StarCoordinates
end ClassicalFPP.SectionEight
