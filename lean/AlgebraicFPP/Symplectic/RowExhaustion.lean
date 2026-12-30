import AlgebraicFPP.Symplectic.DiagonalOrbit
import AlgebraicFPP.Symplectic.UnipotentOrbit
import AlgebraicFPP.Symplectic.SplitLowest

/-! Highest weights of rational representations of the general linear group. -/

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

open Matrix
open scoped ContDiff Manifold Matrix.Norms.Operator
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable {n : ℕ}


/-- The diagonal characters of the highest line of a simple rational
representation have integral, weakly decreasing exponents. -/
theorem row_exists (τ : CompactType A[n]) :
    ∃ a : Fin n → ℤ, Antitone a ∧ RowHighest τ a := by
  obtain ⟨ξ,hξ⟩ := (originalNativeCompactWeightData n).exists_highestWeight τ
  obtain ⟨a,rfl⟩ := split_highest_integral n τ ξ hξ
  obtain ⟨v,hv,hd,hu⟩ := originalCompactMatrixAction_hasHighestWeight n τ a hξ
  refine ⟨a,?_,v,hv,orbit_diagonal τ.action a v hd,orbit_unipotent τ.action v hu⟩
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ m => exact originalCompactType_highestWeight_antitone τ a hξ

end ClassicalFPP.UnitaryPieri
