import ClassicalFPP.SectionFourZeroSignCoordinates
import ClassicalFPP.SectionFourPairCoordinateTransport
import ClassicalFPP.SectionFourOriginalFullRoots
import ClassicalFPP.RationalPointSeparation
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.Jacobson.Semiprimary
import Mathlib.LinearAlgebra.Matrix.Block

/-! The literal minimal split parabolic of the original real symplectic algebra. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (r : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  isKilling_complexification

local notation "B" => ZeroSignCoordinateAlgebra r
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "Idx" => Fin r ⊕ Fin r

/-- The complex points of the actual finite sign coordinate algebra separate its elements. -/
theorem zeroSign_algebraicPointsSeparate : AlgebraicPointsSeparate B := by
  letI : NeZero (Nat.card (ZeroSignCharacters r) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr (Nat.card_pos.ne')⟩
  letI : IsSemisimpleRing B := inferInstance
  letI : IsReduced B := inferInstance
  exact algebraicPointsSeparate_of_reduced_finiteType B

/-- The finite compact inducing Cartan, with its actual zero Lie algebra. -/
def zeroSignCartanPair : PairCoordinates B (Fin 0 → ℂ) where
  inclusion := 0
  adjoint := TauCeti.Comodule.trivial

/-- The original ambient pair restricted to its literal finite sign subgroup. -/
def zeroSignAmbientPair : PairCoordinates B g :=
  coordinateRestrictedPair (originalSymplecticCartanPair r).pairCoordinates (zeroSignRestriction r)

/-- A regular real split grading, in the original real matrix frame. -/
def zeroSplitDiagonal : Idx → ℝ :=
  Sum.elim (fun k : Fin r ↦ (r : ℝ) - k.val) (fun k : Fin r ↦ -((r : ℝ) - k.val))

/-- The minimal split parabolic is the inverse image of the actual
triangular matrix algebra under the original symplectic complexification. -/
def zeroSplitParabolic : LieSubalgebra ℂ g :=
  (lieSubalgebraOfSubalgebra ℂ _
    (Matrix.blockTriangularSubalgebra ℂ ℂ (fun i : Idx ↦ -zeroSplitDiagonal r i))).comap
    ((LieAlgebra.Symplectic.sp (Fin r) ℂ).incl.comp
      (symplecticComplexification (I := Fin r)).toLieHom)

theorem zeroSplitParabolic_mem (X : g) :
    X ∈ zeroSplitParabolic r ↔ ∀ i j : Idx, zeroSplitDiagonal r i < zeroSplitDiagonal r j →
      (symplecticComplexification X).val i j = 0 := by
  change (∀ ⦃i j⦄, -zeroSplitDiagonal r j < -zeroSplitDiagonal r i →
    (symplecticComplexification X).val i j = 0) ↔ _
  simp only [neg_lt_neg_iff]

end ClassicalFPP.SectionFour
