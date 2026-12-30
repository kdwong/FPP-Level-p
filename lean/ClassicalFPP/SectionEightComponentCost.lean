import ClassicalFPP.SectionEightCompactRowMetric

/-! Comparison of lowest weights at fixed central character on a positive component. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ}
  (C : StarCoordinates D n) (hD : D.HasKillingNorm)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "σ" => complexificationConjugation g
local notation "opp" => opposite (n := n)
local notation "R" => orthogonalPairingRootVector (opp) opposite_twice
open SectionFour
variable {F : Type} [CommRing F] [HopfAlgebra ℂ F]
  {Q : ProperThetaStableParabolic P F} (V : BottomLayerCartan D Q)
  (S : Sites (Fin n)) (hg : V.compactGrading = C.diagonalElement S.unitaryGrade)
  (a : ℝ) (ha : 0 < a)
local notation "p₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) a)
local notation "q₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) (-a))
local notation "t₀" => contentLevelIndex (Sites.unitaryGrade S) a
local notation "b₀" => contentNegativeLevelIndex (Sites.unitaryGrade S) a

local notation "I₀" => Fin p₀ ⊕ Fin q₀
local notation "idx" => Sites.componentIndex S a
local notation "φ₀" => realCoordinateWeightMap (StarCoordinates.basis C)

namespace StarCoordinates

variable [Nontrivial (Fin n)]

include hg ha in
/-- At fixed central character the order given by the Levi norm
implies the order given by the usual compact norm of the unitary group. -/
theorem component_cost_le (ξ : Module.Dual ℂ D.h)
    (he : ξ + 2 • V.leviRhoCompact = C.weight S.val - 2 • (Q.rhoU.comp V.includeCompact))
    (u : ℝ) (v w : UnitaryWeight p₀ q₀) (hv : v = C.componentWeight S a ξ u)
    (ht : w.rowTotal = v.rowTotal)
    (hn : let ξ' := ξ + (C.componentDual S a w - C.componentDual S a v)
          let ρ := 2 • V.leviRhoCompact
          D.weightForm (ξ + ρ) (ξ + ρ) ≤ D.weightForm (ξ' + ρ) (ξ' + ρ)) :
    v.cost ≤ w.cost := by
  let x := C.compactRow (ξ + 2 • V.leviRhoCompact)
  let d : I₀ → ℝ := fun i ↦ w.shiftedEntries i - v.shiftedEntries i
  let y := x + S.insertRow a d
  have hx : (φ₀) x = ξ + 2 • V.leviRhoCompact := C.compactRow_real V S ξ he
  have hy : (φ₀) y = ξ + (C.componentDual S a w - C.componentDual S a v) +
      2 • V.leviRhoCompact := by
    dsimp only [y,d]
    rw [map_add,hx,C.insertRow_difference]
    abel
  have hf := C.compactRow_signed V S hg a ξ u v hv
  rw [v.entries_cost,w.entries_cost]
  refine ComponentMetric.compare_cost D.weightForm D.symmetric (C.signedBasis S a)
    (S.signedRow a) (φ₀) (S.signedRow_single a ha) (C.signed_difference V S a ha)
    x y v.shiftedEntries w.shiftedEntries u hf ?_ (v.shifted_sum w ht) ?_ ?_
  · intro i
    change S.signedRow a (x + S.insertRow a d) i = _
    rw [S.signed_add_row a ha]
    change S.signedRow a (C.compactRow (ξ + 2 • V.leviRhoCompact)) i +
      (w.shiftedEntries i - v.shiftedEntries i) = _
    rw [hf]
    ring
  · rw [show y = x + S.insertRow a d from rfl,map_add,add_sub_cancel_left,
      C.insertRow_dual]
  rw [hx,hy]
  exact hn

end StarCoordinates

end ClassicalFPP.SectionEight
