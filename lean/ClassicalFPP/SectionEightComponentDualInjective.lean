import ClassicalFPP.SectionEightComponentInsertion

/-! Both rows are determined by their signed extension to the full compact Cartan. -/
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

include ha in
theorem componentDual_injective : Function.Injective (C.componentDual S a) := by
  intro w v h
  have hd := C.insertRow_difference S a v w
  rw [h,sub_self] at hd
  have hz := realCoordinateWeightMap_injective C.basis (hd.trans (map_zero (φ₀)).symm)
  have he (i : I₀) : w.entries i = v.entries i := by
    have ht := S.signed_add_row a ha 0 (fun j ↦ w.shiftedEntries j - v.shiftedEntries j) i
    rw [hz,add_zero,UnitaryWeight.shifted_sub] at ht
    exact sub_eq_zero.mp (add_left_cancel ((add_zero _).trans ht)).symm
  have ht : w.top = v.top := funext fun i ↦ he (.inl i)
  have hb : w.bottom = v.bottom := funext fun i ↦ he (.inr i)
  cases w
  cases v
  exact congrArg₂ UnitaryWeight.mk ht hb

end StarCoordinates

end ClassicalFPP.SectionEight
