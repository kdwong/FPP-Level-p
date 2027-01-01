import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagLengths

/-! The split form of the ordered real line and plane blocks. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionSeven SectionSeven.SignedOrder
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]

local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)

structure BlockAxes (P : CartanPair A g) (R : IntegralDatum) (J : Type)
    [Fintype J] [DecidableEq J] where
  F : SplitMatrices P R.blockNumber J
  n : ℂ
  nn : n ≠ 0
  nz : ∀ i, F.axis i ≠ 0
  perpendicular : ∀ i j, i ≠ j → κ (F.axis i) (F.axis j) = 0
  norm : ∀ i, κ (F.axis i) (F.axis i) = n * R.blockDimension i

namespace BlockAxes
variable {R : IntegralDatum}

def ofLines (M : SplitMatrices P R.c J)
    (hnz : ∀ i, M.axis i ≠ 0)
    (ho : ∀ i j, i ≠ j → κ (M.axis i) (M.axis j) = 0)
    {n : ℂ} (hn : ∀ i, κ (M.axis i) (M.axis i) = n)
    (hf : 0 < R.f) : BlockAxes P R J := by
  have hne : n ≠ 0 := by
    let i := R.realNumbering (R.realAxis ⟨0,hf⟩)
    exact (hn i) ▸ M.length_ne hnz i
  exact ⟨M.grouped R.blockAt,n,hne,M.group_axis_ne_zero (R := R) ho hn hne,
    M.group_orthogonal R.blockAt ho,M.group_norm (R := R) ho hn⟩

variable (M : BlockAxes P R J)

def dual (a : Grade R.blockNumber) := M.F.dualAxes a M.nz M.perpendicular

theorem character (a : Grade R.blockNumber) (z : Fin R.blockNumber → ℝ) (X : G) :
    R.determinantParameter z ((M.dual a).coordinates X) = M.n⁻¹ * κ (M.F.H z) X :=
  M.F.determinantParameter_apply (R := R) a M.nz M.perpendicular M.norm z X

#print axioms ofLines
#print axioms character
end BlockAxes
end ClassicalFPP.OrdinaryGrading
