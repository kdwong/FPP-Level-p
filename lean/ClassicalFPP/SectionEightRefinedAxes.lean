import ClassicalFPP.SectionEightFineCartan
import ClassicalFPP.SectionEightComponentLabels
import ClassicalFPP.SectionEightUnitaryIndices

/-! The axes of the refined summand in the original compact Cartan. -/
noncomputable section
open Langlands.HarishChandra Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open CompactFactor SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ}
  (C : StarCoordinates D n)
open SectionFour

variable {F : Type} [CommRing F] [HopfAlgebra ℂ F]
  {Q : ProperThetaStableParabolic P F} (V : BottomLayerCartan D Q)
  (S : Sites (Fin n)) (a : ℝ) (ha : 0 < a)
local notation "p₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) a)
local notation "q₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) (-a))
local notation "opp" => opposite (n := n)
local notation "R" => orthogonalPairingRootVector (opp) opposite_twice
local notation "idx" => (fun i : Fin (p₀ + q₀) ↦ Sites.componentIndex S a (finSumFinEquiv.symm i))
local notation "j₀" => Sites.componentAxis S a

include ha in
theorem Sites.componentAxis_fine (i : Fin (p₀ + q₀)) :
    S.componentAxis a i = S.fineAxis ((idx) i) := by
  obtain ⟨i|i,rfl⟩ := finSumFinEquiv.surjective i
  · simp [Sites.componentAxis,Sites.componentIndex,Sites.fineAxis,(S.top_positive a ha i).le]
  simp [Sites.componentAxis,Sites.componentIndex,Sites.fineAxis,
    (S.bottom_negative a ha i).not_ge]

namespace StarCoordinates

include C V in
theorem full_abelian : IsLieAbelian Q.C.h := by
  constructor
  intro H K
  apply Subtype.ext
  apply C.phi.injective
  apply Subtype.ext
  change (C.phi ⁅H.val,K.val⁆).val = (C.phi 0).val
  rw [C.phi.map_lie,map_zero]
  change ⁅(C.phi H.val).val,(C.phi K.val).val⁆ = 0
  rw [C.full_diag V,C.full_diag V,Ring.lie_def,sub_eq_zero]
  ext i k
  rw [diagonal_mul,mul_diagonal]
  by_cases h : i = k
  · subst k
    rw [diagonal_apply_eq,mul_comm]
  simp [diagonal_apply_ne _ h]

theorem fine_axis_matrix (i : Fin n) :
    (C.phi (C.fineCompact S i).val.val).val =
      (R (S.fineAxis i) (S.fineAxis i)).val := by
  rw [C.diag,C.fineCompact_apply,map_smul,C.coords.apply_symm_apply]
  change _ = single (S.fineAxis i) (S.fineAxis i) 1 -
    single (opposite (S.fineAxis i)) (opposite (S.fineAxis i)) 1
  rw [← Matrix.diagonal_single,← Matrix.diagonal_single,Matrix.diagonal_sub]
  apply congrArg Matrix.diagonal
  funext b
  rcases b with k|k <;> by_cases h : 0 ≤ S.val i <;> by_cases hi : k = i <;>
    simp [Sites.fineAxis,opposite,diagonalEntries,Sites.orientation,h,Pi.single_apply,hi]

def componentAxes (i : Fin (p₀ + q₀)) : D.h := C.fineCompact S ((idx) i)

include ha in
theorem component_axis_matrix (i : Fin (p₀ + q₀)) :
    (C.phi (C.componentAxes S a i).val.val).val =
      (R ((j₀) i) ((j₀) i)).val := by
  rw [componentAxes,C.fine_axis_matrix,S.componentAxis_fine a ha i]

end StarCoordinates

end ClassicalFPP.SectionEight
