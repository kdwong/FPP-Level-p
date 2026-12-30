import AlgebraicFPP.Symplectic.PieriHighest
import AlgebraicFPP.Symplectic.PieriBoxes
import ClassicalFPP.SectionFourOriginalPieriTheorem

/-! The two rational Pieri inclusions for a single compact factor. -/

noncomputable section
open WithConv LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 640000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryPieri
attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp

local notation "A[" r "]" => compactSymplecticCoordinateAlgebra r
local notation "G[" r "]" => Matrix.GeneralLinearGroup (Fin r) ℂ
local notation "V[" r "]" => Fin r → ℂ

private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable {n : ℕ} {τ δ : CompactType A[n]} {a : Fin n → ℤ}

theorem up_occurs (i : Fin n) (ha : Antitone a) (hi : Antitone (up a i))
    (hτ : RowHighest τ a) (hδ : RowHighest δ (up a i)) :
    δ.Occurs (compactPieriTensorCoaction τ (centralNativeCompactDefining n)) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    exact original_rational_tensor_occurrence m τ δ (centralNativeCompactDefining (m+1))
      a (up a i) ha hi hτ.native hδ.native _ (up_conditions a i hi)

theorem down_occurs (i : Fin n) (ha : Antitone a) (hi : Antitone (down a i))
    (hτ : RowHighest τ a) (hδ : RowHighest δ (down a i)) :
    δ.Occurs (compactPieriTensorCoaction τ (dualDefining n)) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    exact original_rational_tensor_occurrence m τ δ (dualDefining (m+1))
      a (down a i) ha hi hτ.native hδ.native _ (down_conditions a i hi)

end ClassicalFPP.UnitaryPieri
