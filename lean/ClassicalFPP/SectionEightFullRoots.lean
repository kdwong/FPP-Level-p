import ClassicalFPP.SectionEightDiagonalBasis
import ClassicalFPP.SectionEightFullCartan
import ClassicalFPP.SignedRowRoots

/-! The full root system on the isotropic diagonal, with arbitrary folding signs. -/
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
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {n : ℕ}

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "J" => Fin n ⊕ Fin n
namespace StarCoordinates
variable (C : StarCoordinates D n)
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B} (T : BottomLayerCartan D Q)
local notation "opp" => opposite (n := n)
local notation "color" => side (n := n)

def fullWeights : J → Module.Dual ℂ Q.C.h := Sum.elim (C.fullBasis T) (-⇑(C.fullBasis T))

theorem fullWeights_apply (i : J) (Z : Q.C.h) :
    C.fullWeights T i Z = diagonalEntries (C.fullCoords T Z) i := by
  cases i <;> simp [fullWeights,diagonalEntries,fullBasis_apply]

theorem full_root_range :
    Set.range Q.C.rootSystem.root = compactRowCoordinateRoots (Fin 0) (C.fullBasis T) := by
  have hd (Z : Q.C.h) : (C.phi.toLieHom Z.val).val =
      diagonal (fun i ↦ C.fullWeights T i Z) := by
    simp_rw [C.fullWeights_apply]
    exact C.full_diag T Z
  exact C.diagonal_range Q.C (C.fullBasis T) hd

def height (Q : ProperThetaStableParabolic P B) : Module.Dual ℂ Q.C.h →+ ℝ :=
  (Complex.reLm.comp ((LinearMap.applyₗ Q.grading).restrictScalars ℝ)).toAddMonoidHom

def foldedBasis : Module.Basis (Fin n) ℂ (Module.Dual ℂ Q.C.h) :=
  nonnegativeHeightBasis (C.fullBasis T) (height Q)

theorem folded_root_range :
    Set.range Q.C.rootSystem.root = compactRowCoordinateRoots (Fin 0) (C.foldedBasis T) := by
  rw [foldedBasis,nonnegativeHeightBasis_roots,C.full_root_range T]

theorem folded_height (i : Fin n) :
    ((C.foldedBasis T i) Q.grading).re = |(C.coords T.compactGrading i).re| := by
  have h := nonnegativeHeightBasis_height (C.fullBasis T) (height Q) i
  change ((C.foldedBasis T i) Q.grading).re = |(C.fullBasis T i Q.grading).re| at h
  have e := C.fullBasis_include T i T.compactGrading
  rw [T.grading_eq] at e
  rwa [e] at h

end StarCoordinates
end ClassicalFPP.SectionEight
