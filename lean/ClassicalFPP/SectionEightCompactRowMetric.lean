import ClassicalFPP.SectionEightComponentInsertion
import ClassicalFPP.SectionEightRadicalShift
import ClassicalFPP.PairedRealSpan
import AlgebraicFPP.RealShiftCharacter

/-! The shifted compact weight is real and restricts to the prescribed unitary rows. -/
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

variable (ξ : Module.Dual ℂ D.h)
    (he : ξ + 2 • V.leviRhoCompact =
      C.weight S.val - 2 • (Q.rhoU.comp V.includeCompact))

def compactRow (η : Module.Dual ℂ D.h) : Fin n → ℝ := fun i ↦ (C.basis.repr η i).re

include he in
theorem compactRow_real :
    (φ₀) (C.compactRow (ξ + 2 • V.leviRhoCompact)) = ξ + 2 • V.leviRhoCompact := by
  rw [he]
  apply C.basis.repr.injective
  ext i : 1
  rw [realCoordinateWeightMap_coefficients]
  apply Complex.ext
  · exact Complex.ofReal_re _
  rw [Complex.ofReal_im,map_sub,Finsupp.sub_apply,weight,
    realCoordinateWeightMap_coefficients]
  have h := typeD_real_coordinate Q.C.rootSystem (C.fullBasis V)
    (C.full_root_range V) Q.rhoU_mem_real i
  rw [two_smul,map_add,Finsupp.add_apply,C.repr_restrict]
  simp [h]

include hg in
theorem compactRow_signed (u : ℝ) (v : UnitaryWeight p₀ q₀)
    (hv : v = C.componentWeight S a ξ u) (i : I₀) :
    S.signedRow a (C.compactRow (ξ + 2 • V.leviRhoCompact)) i =
      v.shiftedEntries i - u := by
  rw [hv]
  rcases i with k|k
  · simp only [Sites.signedRow,Sum.elim_inl,compactRow,map_add,Finsupp.add_apply,
      C.unitary_compact_level V S hg a,UnitaryWeight.shiftedEntries,componentWeight]
    norm_num [Complex.mul_re]
    <;> ring
  simp only [Sites.signedRow,Sum.elim_inr,compactRow,map_add,Finsupp.add_apply,
    C.bottom_compact_level V S hg a,UnitaryWeight.shiftedEntries,componentWeight]
  norm_num [Complex.mul_re]
  <;> ring

end StarCoordinates

end ClassicalFPP.SectionEight
