import ClassicalFPP.ComplexRankOneRadical

/-! The compact directions at the terminal wall and the two dual rows. -/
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

/-- The remaining split directions centralize the rank-one subalgebra. -/
structure Commutes (Z : g) : Prop where
  e : ⁅Z,E⁆ = 0
  f : ⁅Z,F⁆ = 0
  ep : ∀ i, ⁅Z,L.ep i⁆ = 0
  fp : ∀ i, ⁅Z,L.fp i⁆ = 0

/-- Expansion in the positive row by pairing with the negative row. -/
def InPositive (X : g) [Fintype ι] : Prop :=
  X = B F X • E + ∑ i, B (L.fp i) X • L.ep i

/-- Expansion in the negative row by pairing with the positive row. -/
def InNegative (X : g) [Fintype ι] : Prop :=
  X = B E X • F + ∑ i, B (L.ep i) X • L.fp i

variable {L} {Z : g}

theorem Commutes.coroot (h : L.Commutes Z) : ⁅Z,H⁆ = 0 := by
  rw [ComplexRankOne.coroot,leibniz_lie,h.e,h.f,zero_lie,lie_zero,add_zero]

theorem Commutes.down (h : L.Commutes Z) (i : ι) : ⁅Z,P i⁆ = 0 := by
  rw [ComplexRankOne.down,leibniz_lie,h.ep,h.f,zero_lie,lie_zero,add_zero]

theorem Commutes.up (h : L.Commutes Z) (i : ι) : ⁅Z,Q i⁆ = 0 := by
  rw [ComplexRankOne.up,leibniz_lie,h.e,h.fp,zero_lie,lie_zero,add_zero]

theorem Commutes.axial (h : L.Commutes Z) : ⁅Z,L.axialRoot⁆ = 0 := by
  rw [axialRoot,LieRing.lie_add,h.coroot,lie_sub,h.e,h.f,sub_zero,add_zero]

theorem Commutes.upper (h : L.Commutes Z) (i : ι) : ⁅Z,L.upperRoot i⁆ = 0 := by
  rw [upperRoot,LieRing.lie_add,h.up,h.fp,add_zero]

theorem Commutes.lower (h : L.Commutes Z) (i : ι) : ⁅Z,L.lowerRoot i⁆ = 0 := by
  rw [lowerRoot,lie_sub,h.down,h.ep,sub_zero]

theorem Commutes.defects_zero {S Y : g} (h : L.Commutes (S-A))
    (hy : Y ∈ nonnegativeAdjointSubalgebra S) :
    L.defect Y = 0 ∧ (∀ i, L.downDefect i Y = 0) ∧ (∀ i, L.upDefect i Y = 0) := by
  have he {X : g} (hx : ⁅S-A,X⁆ = 0) : ⁅S,X⁆ = ⁅A,X⁆ := by
    rwa [sub_lie,sub_eq_zero] at hx
  refine ⟨L.orthogonal (r := 2) (by norm_num) ?_ hy,fun i ↦
    L.orthogonal (r := 1) (by norm_num) ?_ hy,fun i ↦
    L.orthogonal (r := 1) (by norm_num) ?_ hy⟩
  · rw [he h.axial,L.axial_eigen]
    norm_num
  · rw [he (h.upper i),L.upper_eigen,Complex.ofReal_one,one_smul]
  rw [he (h.lower i),L.lower_eigen,Complex.ofReal_one,one_smul]

end ComplexRankOne
end ClassicalFPP
