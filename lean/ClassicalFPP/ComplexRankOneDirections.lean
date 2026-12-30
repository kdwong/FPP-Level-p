import ClassicalFPP.ComplexRankOneCoordinates

/-! The Lie algebra correction at a complex rank-one wall. -/
noncomputable section
open LieAlgebra
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP

namespace ComplexRankOne
variable {g ι : Type} [LieRing g] [LieAlgebra ℂ g] (L : ComplexRankOne g ι)
local notation "E" => L.e
local notation "F" => L.f
local notation "H" => L.coroot
local notation "A" => L.axis
local notation "B" => L.form
local notation "P" i:arg => L.down i
local notation "Q" i:arg => L.up i

/-- The distinguished circle and the two root directions transverse
to it in the complexified compact algebra. -/
abbrev Directions (ι : Type) := Option (ι ⊕ ι)

def rotation : Directions ι → g
  | none => L.circle
  | some (.inl i) => P i
  | some (.inr i) => Q i

def root : Directions ι → g
  | none => L.axialRoot
  | some (.inl i) => L.upperRoot i
  | some (.inr i) => L.lowerRoot i

def coefficient (i : Directions ι) : g →ₗ[ℂ] ℂ := B (L.root i)

variable [Fintype ι]

/-- Compact part transverse to the terminal minimal parabolic. -/
def correction : g →ₗ[ℂ] g :=
  ∑ i, (L.coefficient i).smulRight (L.rotation i)

theorem correction_apply (Y : g) :
    L.correction Y = ∑ i, L.coefficient i Y • L.rotation i := by
  rw [correction,LinearMap.sum_apply]
  rfl

theorem correction_sum (Y : g) :
    L.correction Y = L.defect Y • L.circle +
      ((∑ i, L.downDefect i Y • P i) + ∑ i, L.upDefect i Y • Q i) := by
  rw [L.correction_apply,Fintype.sum_option,Fintype.sum_sum_type]
  rfl

theorem correction_e (Y : g) : ⁅L.correction Y,E⁆ =
    L.defect Y • E + ∑ i, L.downDefect i Y • L.ep i := by
  have hz (i : ι) : ⁅Q i,E⁆ = 0 := L.vanish_e i
  simp only [L.correction_sum,add_lie,sum_lie,smul_lie,L.circle_e,L.down_e,hz,smul_zero,
    Finset.sum_const_zero,add_zero]

theorem correction_f (Y : g) : ⁅L.correction Y,F⁆ =
    -(L.defect Y • F + ∑ i, L.upDefect i Y • L.fp i) := by
  have hz (i : ι) : ⁅P i,F⁆ = 0 := L.vanish_f i
  simp only [L.correction_sum,add_lie,sum_lie,smul_lie,L.circle_f,L.up_f,hz,smul_zero,
    Finset.sum_const_zero,zero_add,smul_neg,Finset.sum_neg_distrib,neg_add]

theorem correction_zero {S Y : g} (h : L.Commutes (S-A))
    (hy : Y ∈ nonnegativeAdjointSubalgebra S) : L.correction Y = 0 := by
  obtain ⟨h₀,h₁,h₂⟩ := h.defects_zero hy
  simp only [L.correction_sum,h₀,h₁,h₂,zero_smul,Finset.sum_const_zero,add_zero]

theorem correction_commutes {Z : g} (h : L.Commutes Z) (Y : g) : ⁅Z,L.correction Y⁆ = 0 := by
  simp only [L.correction_sum,LieRing.lie_add,lie_sum,LieAlgebra.lie_smul,circle,
    h.coroot,h.down,h.up,smul_zero,Finset.sum_const_zero,add_zero]

end ComplexRankOne
end ClassicalFPP
